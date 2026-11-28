"""Rebuild the prime-seed proofs and their research dependencies with the registry toolchain."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
HERE = Path(__file__).resolve().parent


def command(args, cwd=None):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formal_conjectures", type=Path)
    parser.add_argument("companion", type=Path)
    parser.add_argument("--lean", type=Path, help="Path to the Lean 4.33.1 executable")
    args = parser.parse_args()
    fc = args.formal_conjectures.resolve()
    mathlib = fc / ".lake/packages/mathlib"
    for folder, want in ((fc, FC), (mathlib, MATHLIB)):
        actual = command(["git", "rev-parse", "HEAD"], folder)
        if actual != want:
            raise SystemExit(f"Expected {want} in {folder}, got {actual}")
    lean = str(args.lean.resolve()) if args.lean else command(["lake", "env", "which", "lean"], fc)
    version = command([lean, "--version"])
    if "version 4.33.1," not in version:
        raise SystemExit(f"Unexpected toolchain: {version}")
    print(version, f"Formal Conjectures {FC}", f"Mathlib {MATHLIB}", sep="\n", flush=True)

    sources = {p.stem: p for p in HERE.glob("*.lean")}
    for line in (HERE / "companion.sha256").read_text().splitlines():
        digest, name = line.split(maxsplit=1)
        path = args.companion / name
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Companion source mismatch: {name}")
        sources[".".join(Path(name).with_suffix("").parts)] = path
    libs = [fc / ".lake/build/lib/lean", *sorted((fc / ".lake/packages").glob("*/.lake/build/lib/lean"))]
    with tempfile.TemporaryDirectory(prefix="erdos142-prime-seed-") as directory:
        root = Path(directory)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [root, *libs])))
        done = set()

        def build(module):
            if module in done:
                return ""
            path = sources[module]
            body = path.read_text()
            for dep in re.findall(r"^(?:public )?import (\S+)$", body, re.M):
                if dep in sources:
                    build(dep)
            rel = Path(*module.split(".")).with_suffix(".lean")
            (root / rel).parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(path, root / rel)
            print(f"Checking {module}", flush=True)
            proc = subprocess.run(
                [lean, "-j2", "-o", str(rel.with_suffix(".olean")), str(rel)],
                cwd=root, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            if proc.returncode or (path.parent == HERE and "warning:" in proc.stdout):
                raise SystemExit(proc.stdout or f"Lean exited with {proc.returncode}")
            done.add(module)
            return proc.stdout

        audit = build("Audit")
        for name in re.findall(r"^#print axioms (\S+)", (HERE / "Audit.lean").read_text(), re.M):
            match = re.search(re.escape(f"'{name}' depends on axioms: [") + r"(.*?)\]", audit, re.S)
            if not match:
                raise SystemExit(f"Missing axiom report for {name}: {audit}")
            used = {part.strip() for part in match.group(1).split(",")}
            if used - ALLOWED:
                raise SystemExit(f"Unexpected axioms for {name}: {used - ALLOWED}")
        print(audit.rstrip())
        print(f"Checked {len(done)} modules including the audit.")


if __name__ == "__main__":
    run()
