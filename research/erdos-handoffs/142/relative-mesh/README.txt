Erdős #142 | Extremal cardinality between squares
Thomas Fredrickson (@thomasfredrickson), with Codex

Research-note.txt gives the finite uniform bounds and the asymptotic
equivalence. Erdos142RelativeMesh.lean contains the proofs.
RelativeMeshAudit.lean lists the eight public declarations.

Build the dependencies using the nested source archives, beginning with
prerequisites/Erdos142-blocker-distribution-replay.zip. The moving-band
proof is independent of this package and is not needed to replay it.

  python3 replay.py --formal-conjectures /path/to/formal-conjectures --lean /path/to/lean --interval-build /path/to/critical-build --scale-build /path/to/higher-build --separation-build /path/to/scale-separation-build --arithmetic-build /path/to/arithmetic-build --blocker-build /path/to/shared-blocker-build --distribution-build /path/to/blocker-distribution-build --build ./fresh-mesh-check

The replay verifies the pins, elaborates in an empty output directory
with warnings promoted to errors, and checks the transitive axioms of
all eight theorems. The clean-build record is in verification.txt.
