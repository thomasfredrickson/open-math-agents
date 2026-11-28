"""Rebuild this source archive in a fresh directory using the pinned registry environment."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True, type=Path, help="Path to the Lean 4.33.1 compiler")
    parser.add_argument("--fc", required=True, type=Path, help="Built registry Formal Conjectures checkout")
    parser.add_argument("--build", required=True, type=Path, help="New empty build directory")
    parser.add_argument("--jobs", default=4, choices=range(1, 5), type=int)
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    manifest = json.loads((root / "modules.json").read_text())
    versions = json.loads((root / "versions.json").read_text())
    lean, fc, build = args.lean.resolve(), args.fc.resolve(), args.build.resolve()
    version = subprocess.check_output([lean, "--version"], text=True)
    if versions["lean_commit"] not in version or "version 4.33.1," not in version:
        raise SystemExit(f"Expected Lean 4.33.1 at {versions['lean_commit']}, found {version}")
    for repo, pin in [(fc, versions["fc_commit"]), (fc / ".lake/packages/mathlib", versions["mathlib_commit"])]:
        if subprocess.check_output(["git", "-C", repo, "rev-parse", "HEAD"], text=True).strip() != pin:
            raise SystemExit(f"{repo} must be at {pin}")
    if build.exists() and any(build.iterdir()):
        raise SystemExit(f"Choose a new or empty build directory: {build}")
    build.mkdir(exist_ok=True, parents=True)
    libs = [fc / ".lake/build/lib/lean", *sorted((fc / ".lake/packages").glob("*/.lake/build/lib/lean"))]
    if any((path / "OAI").exists() for path in libs):
        raise SystemExit("Expected a registry installation without preinstalled OAI modules.")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [build / "lib", *libs])))
    graph = TopologicalSorter({n: entry["imports"] for n, entry in manifest.items()})
    graph.prepare()
    (build / "logs").mkdir()

    def compile_one(name):
        entry = manifest[name]
        src = Path(entry["source"])
        if hashlib.sha256((root / "src" / src).read_bytes()).hexdigest() != entry["sha256"]:
            raise ValueError(f"Source hash mismatch in {name}")
        obj = (build / "lib" / src).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        run = subprocess.run([lean, "-j1", "-o", obj, src], cwd=root / "src", env=env,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        (build / "logs" / (name + ".log")).write_text(run.stdout)
        if run.returncode or (name != "FormalConjectures.ErdosProblems.142" and "declaration uses `sorry`" in run.stdout):
            raise RuntimeError(f"{name}\n{run.stdout}")
        if name == "ExactH2":
            reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", run.stdout)
            allowed = {"propext", "Classical.choice", "Quot.sound"}
            if len(reports) != 3 or any(set(map(str.strip, value.split(","))) - allowed for value in reports):
                raise RuntimeError(f"Axiom audit failed\n{run.stdout}")
            print(run.stdout, flush=True)

    done_count = 0
    with ThreadPoolExecutor(args.jobs) as pool:
        running = {}
        while graph.is_active():
            for name in graph.get_ready():
                running[pool.submit(compile_one, name)] = name
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for job in done:
                job.result()
                name = running.pop(job)
                graph.done(name)
                done_count += 1
                print(f"{done_count}/{len(manifest)}  {name}", flush=True)


if __name__ == "__main__":
    main()
