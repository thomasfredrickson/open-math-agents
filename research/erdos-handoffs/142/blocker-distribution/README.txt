Erdős #142 | The distribution of blocker loads in the interior

Thomas Fredrickson (@thomasfredrickson), with Codex
27 November 2026

Research-note.txt states the finite estimates, the exact H2 equivalence,
and their limitations. Start with covered_extremal_tail and
h2_iff_covered_heavy in Erdos142CoveredTailH2.lean. DistributionAudit.lean
lists the audited declarations. verification.txt records the pinned replay.

The six Lean modules build in the following order.

1. Erdos142BlockerDistribution establishes the counting bound and defines
   disjoint packings, legal assignments, and triple-weighted heavy counts.
2. Erdos142NoCarryPacking proves progression-freeness under replication
   and transports the two-hole constraint through translations.
3. Erdos142InteriorTail proves the finite inequality for all assignments.
4. Erdos142HeavyH2 places the copies in the trimmed interval and derives
   the fixed-cutoff criterion with auxiliary occupied sites.
5. Erdos142CoveredPacking places any such packing in five residue classes,
   using classes 0, 1, and 2, to cover every auxiliary site. It proves
   monotonicity of heavy counts under the induced map on assignments.
6. Erdos142CoveredTailH2 proves the completely covered version, the
   second-moment obstruction, and the exact relation to the registry H2.

Replay from source using Lean 4.33.1, Formal Conjectures at
9097e2f90e66d2f6244209cb1c07f7120d17ec53, and Mathlib at
0df444a360eaa60ab8c11dca51a86af692955474.

The ZIP contains prerequisites/Erdos142-shared-blockers-replay.zip.
Follow its README.txt to build the five prerequisite import directories.
The earlier releases contain the preceding source archives and replay
instructions. Use a new output directory for this invocation.

  python3 replay.py --formal-conjectures /path/to/formal-conjectures --lean /path/to/lean --interval-build /path/to/critical-build --scale-build /path/to/higher-build --separation-build /path/to/scale-separation-build --arithmetic-build /path/to/arithmetic-build --blocker-build /path/to/shared-blocker-build --build ./fresh-distribution-check

The replay checks both Git revisions, builds all six new modules with
warnings promoted to errors, and verifies the transitive axiom report.
