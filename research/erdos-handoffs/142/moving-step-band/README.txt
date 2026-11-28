Erdős #142 | Moving intervals of steps
Thomas Fredrickson (@thomasfredrickson), with Codex

Research-note.txt contains the candidate, construction, positive upper
bound, precise H2 equivalence and limitations. Begin with moving_band
in Erdos142MovingBand.lean. The width is fixed before both j and X.

Run the small exhaustive check with Python 3.

  python3 check_example.py

Use the pins recorded in verification.txt for the Lean replay. Build
the prerequisites using prerequisites/Erdos142-blocker-distribution-replay.zip
and its nested source archives, following their README.txt files.

  python3 replay.py --formal-conjectures /path/to/formal-conjectures --lean /path/to/lean --interval-build /path/to/critical-build --scale-build /path/to/higher-build --separation-build /path/to/scale-separation-build --arithmetic-build /path/to/arithmetic-build --blocker-build /path/to/shared-blocker-build --distribution-build /path/to/blocker-distribution-build --build ./fresh-moving-band-check

The replay checks the project and Mathlib revisions, builds all seven
new modules in a fresh output directory with warnings promoted to errors,
and checks the transitive axioms for all 19 public theorems. StepBandAudit.lean
lists the declarations. The source license is included.
