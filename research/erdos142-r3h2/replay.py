"""Run from a terminal with Lake on PATH and a built copy of the registry pin."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

FORMAL_CONJECTURES = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AUDITS = {
    "SharedDensityBounds": [
        "Erdos142PatchInterface.R3SharedBounds.four_term",
        "Erdos142PatchInterface.R3SharedBounds.five_and_above",
        "Erdos142PatchInterface.R3SharedBounds.window_from_pointwise",
    ],
    "Erdos142SparseDescent": ["Erdos142Lifting.one_dimensional_zero_rank_lifting"],
    "RationalLifting": ["Erdos142Lifting.rank_one_rational_polynomial_lift",
                        "Erdos142Lifting.rational_lowest_layer_quotient",
                        "Erdos142Lifting.exists_positive_lifting_iff_uncontrolled"],
    "Erdos142RationalRows": ["Erdos142Lifting.rational_rows_periodic",
                            "Erdos142Lifting.rational_rows_lift"],
    "AffineDriftLifting": [
        "Erdos142Lifting.progression_drift_lift",
        "Erdos142Lifting.rank_one_affine_detuned_lift",
        "Erdos142Lifting.rank_one_affine_biased_lift",
        "Erdos142Lifting.moving_rational_rows_lift",
    ],
    "DriftLowestLayer": [
        "Erdos142Lifting.drift_lowest_layer_quotient",
        "Erdos142Lifting.drift_single_layer_lift",
    ],
    "AffineFreezingObstruction": [
        "Erdos142Lifting.frozen_affine_length",
        "Erdos142Lifting.irrational_affine_no_long_freeze",
        "Erdos142Lifting.twoIntervalSupport_apFree",
        "Erdos142Lifting.doubling_breaks_interval_apFree",
        "Erdos142Lifting.one_turn_excludes_global_rational_model",
    ],
    "TerminalBoxCap": [
        "Erdos142Lifting.apFree_dense_progression_length",
        "Erdos142Lifting.scored_patch_length_cap",
        "Erdos142Lifting.fixed_density_floor_excludes_scored_boxes",
        "Erdos142Lifting.absolute_target_length_cap",
        "Erdos142Lifting.fixed_target_floor_excludes_scored_boxes",
    ],
    "CutoffWindowLifting": ["Erdos142Lifting.cutoff_budget",
                           "Erdos142Lifting.mean_surplus_lifting",
                           "Erdos142Lifting.absolute_slice_of_patch_reset",
                           "Erdos142Lifting.arbitrary_patch_lift_of_root_room",
                           "Erdos142Lifting.cutoff_window_lifting",
                           "Erdos142Lifting.bounded_rank_cutoff_window"],
    "BeyondCutoffLifting": ["Erdos142Lifting.uncontrolled_iff_beyond_cutoff",
                           "Erdos142Lifting.exists_positive_lifting_iff_beyond_cutoff"],
    "BeyondCutoffLower": ["Erdos142PatchInterface.lower_variant_of_prime_seed_and_beyond_cutoff"],
    "LowerVariant": ["Erdos142PatchInterface.lower_variant_of_prime_seed_and_uncontrolled_lifting"],
    "PatchSourceBridge": ["Erdos142PatchInterface.source_of_prime_seed_and_positive_rank"],
    "CRTWeightFourier": ["OAI.Erdos3.exists_crtProgressionWeight_fourier"],
    "WindowLocalization": ["OAI.Erdos3.prime_box_window_of_global_score"],
    "ScoredWindowCRT": ["OAI.Erdos3.exists_scored_windowed_crt_patch_of_cyclic"],
    "IntegralChartKernel": ["OAI.Erdos3.exists_scored_kernel_of_chart_partition"],
    "GeometricScaleReuse": ["Erdos142PatchInterface.geometric_density_of_two_remaining_inputs",
                           "Erdos142PatchInterface.reciprocal_set_of_two_inputs_and_three_term"],
    "RemainingDensityTargets": ["Erdos142PatchInterface.split_lengths_of_pointwise",
                               "Erdos142PatchInterface.five_term_series_of_pointwise",
                               "Erdos142PatchInterface.polylog_coloring_of_pointwise"],
    "FullReciprocalBranch": ["Erdos142PatchInterface.reciprocal_set_of_two_remaining_inputs",
                             "Erdos142PatchInterface.lower_variant_of_two_remaining_inputs"],
    "CheckedTerminal": ["OMA.solution"],
    "AffinePatchReuse": ["Erdos142PatchInterface.affine_descent_of_patch_source"],
    "CheckedPatchConsequences": ["Erdos142PatchInterface.density_bounds_from_two_remaining_inputs"],
}

def output(args, cwd):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formal_conjectures", type=Path)
    parser.add_argument("--only", nargs="+", choices=sorted(AUDITS), help="Replay selected endpoints and their dependencies")
    args = parser.parse_args()
    fc = args.formal_conjectures.resolve()
    for path, commit in [(fc, FORMAL_CONJECTURES), (fc / ".lake/packages/mathlib", MATHLIB)]:
        if output(["git", "rev-parse", "HEAD"], path) != commit:
            raise SystemExit(f"Expected {commit} in {path}")
    lean = output(["lake", "env", "which", "lean"], fc)
    if not re.search(r"\bversion 4\.33\.1\b", output([lean, "--version"], fc)):
        raise SystemExit("Use the pinned Lean 4.33.1 toolchain")
    lake_paths = output(["lake", "env", "printenv", "LEAN_PATH"], fc).split(os.pathsep)
    libraries = [str((fc / item).resolve()) for item in lake_paths if item]
    src = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix="erdos142-replay-") as directory:
        root = Path(directory)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(root), *libraries]))
        modules = {}
        for path in sorted(src.rglob("*.lean")):
            rel = path.relative_to(src)
            key = ".".join(rel.with_suffix("").parts)
            modules[key] = rel
            (root / rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, root / rel)
        done = set()
        def build(module):
            if module in done:
                return
            source = modules[module]
            body = (root / source).read_text()
            for imported in re.findall(r"^import (\S+)\s*$", body, re.M):
                if imported in modules:
                    build(imported)
            print(f"Checking {module}", flush=True)
            subprocess.run([lean, "-j2", "-o", str(source.with_suffix(".olean")), str(source)],
                           cwd=root, env=env, check=True)
            done.add(module)
        for module in args.only or AUDITS:
            names = AUDITS[module]
            build(module)
            commands = [f"import {module}", "/-! Axiom audit for this standalone module. -/"]
            commands += ["#print axioms " + n for n in names]
            (root / "Audit.lean").write_text("\n".join(commands) + "\n")
            result = subprocess.check_output([lean, "-j2", "Audit.lean"], cwd=root, env=env, text=True)
            for name in names:
                match = re.search(re.escape("'" + name + "' depends on axioms: [") + r"(.*?)\]", result, re.S)
                if not match:
                    if f"'{name}' does not depend on any axioms" in result:
                        continue
                    raise SystemExit(f"Missing axiom report for {name}: {result}")
                used = {x.strip() for x in match.group(1).split(",")}
                if used - AXIOMS:
                    raise SystemExit(f"Unexpected axioms for {name}: {used - AXIOMS}")
            print(result.strip(), flush=True)

if __name__ == "__main__":
    main()
