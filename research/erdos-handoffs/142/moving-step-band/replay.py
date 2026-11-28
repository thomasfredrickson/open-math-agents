"""Replay the moving-band theorems against their pinned prerequisite builds."""
import argparse
import os
import re
from pathlib import Path
import shutil
import subprocess

FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
MODULES = ['Erdos142StepDigits', 'Erdos142StepPattern', 'Erdos142BandCopies', 'Erdos142BandCompletion', 'Erdos142MovingBand', 'Erdos142BandCapacity', 'Erdos142BandH2']
THEOREMS = {'StepBands': ['rigid', 'encode_formula', 'encode_injective', 'encode_free', 'pattern_mem', 'site_label', 'pattern_unique', 'pattern_bounds', 'vertex_line', 'tiles_decode', 'shifted_choices', 'encode_bound', 'band_copies', 'complete_band', 'moving_band', 'grid_capacity', 'band_capacity', 'h2_iff_prescribed_band', 'h2_iff_half_cutoff']}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def git_revision(repo):
    return subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("formal-conjectures", "lean", "interval-build", "scale-build", "separation-build", "arithmetic-build", "blocker-build", "distribution-build", "build"):
        parser.add_argument("--" + flag, required=True, type=Path)
    args = parser.parse_args()
    fc = args.formal_conjectures.resolve()
    lean = args.lean.resolve()
    intervals = args.interval_build.resolve()
    scales = args.scale_build.resolve()
    separation = args.separation_build.resolve()
    arithmetic = args.arithmetic_build.resolve()
    blockers = args.blocker_build.resolve()
    distribution = args.distribution_build.resolve()
    build = args.build.resolve()
    src = Path(__file__).resolve().parent

    version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    if not version.startswith("Lean (version 4.33.1,"):
        parser.error(f"Unexpected Lean version: {version}")
    for repo, expected in [(fc, FC), (fc / ".lake/packages/mathlib", MATHLIB)]:
        if git_revision(repo) != expected:
            parser.error(f"Unexpected revision in {repo}, expected {expected}")
    for prerequisite in [distribution / "Erdos142CoveredTailH2.olean", blockers / "Erdos142InteriorPacking.olean", intervals / "Erdos142ScalarPort.olean", scales / "Erdos142FiveTerm.olean", separation / "Erdos142GoodScales.olean", arithmetic / "Erdos142ShortTriples.olean", arithmetic / "Erdos142RegularDrops.olean"]:
        if not prerequisite.is_file():
            parser.error(f"Missing prerequisite {prerequisite}")
    if build.exists() and any(build.iterdir()):
        parser.error("The output build directory must be new or empty")
    build.mkdir(parents=True, exist_ok=True)
    libraries = [build, distribution, blockers, arithmetic, separation, intervals, scales, fc / ".lake/build/lib/lean"]
    libraries.extend(sorted((fc / ".lake/packages").glob("*/.lake/build/lib/lean")))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libraries)))

    def compile_module(name):
        command = [str(lean), "-j2", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"]
        proc = subprocess.run(command, cwd=build, env=env, capture_output=True, text=True)
        output = proc.stdout + proc.stderr
        if proc.returncode:
            raise SystemExit(output or f"Lean exited with {proc.returncode}")
        return output

    report = [version, f"Formal Conjectures {FC}", f"Mathlib {MATHLIB}"]
    for name in MODULES:
        shutil.copyfile(src / (name + ".lean"), build / (name + ".lean"))
        compile_module(name)
        report.append(f"Compiled {name}.lean")
    names = [f"{ns}.{thm}" for ns, thms in THEOREMS.items() for thm in thms]
    audit_source = "\n".join([*("import " + name for name in MODULES),
                              "", "/-! Axiom audit for the moving-band proofs. -/", "",
                              *("#print axioms " + name for name in names), ""])
    (build / "StepBandAudit.lean").write_text(audit_source)
    audit = compile_module("StepBandAudit")
    found = {}
    for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", audit):
        found[name] = {a.strip() for a in axioms.split(",") if a.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", audit):
        found[name] = set()
    for name in names:
        if name not in found or found[name] - ALLOWED_AXIOMS:
            raise SystemExit(f"Unexpected axiom audit for {name}\n{audit}")
    report += [audit.strip(), f"Passed all {len(names)} declaration checks."]
    result = "\n".join(report) + "\n"
    (build / "verification.txt").write_text(result)
    print(result, end="")


if __name__ == "__main__":
    main()
