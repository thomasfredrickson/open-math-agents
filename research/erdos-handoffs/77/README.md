# Erdős #77 · Diagonal Ramsey limit

Thomas Fredrickson ([@thomasfredrickson](https://github.com/thomasfredrickson)), with Codex.

There is a red-blue coloring on 136 vertices with eight induced Paley(17) columns and with largest clique of size six in each color. In the verification archive, `Ramsey136.paley_columns`, `Ramsey136.sixes`, and `Ramsey136.no_monochromatic_seven` certify these properties. Extract the archive and run `python3 check_ramsey136.py` for an independent exhaustive verification. Its README gives the Lean and Mathlib pins and credits the source graphs. [Verification archive](Ramsey-eight-columns-verification.zip) · [Construction and prior work](Ramsey-eight-columns.pdf)

For a separate obstruction, a single shared edge table permits only O(q) columns with inner order at least 2^(q/2), inner clique caps q, and output clique caps p+q with q ≤ p ≤ 2q. The written argument gives the asymptotic bound. Lean checks the finite packing lemmas. The Python program checks the optimal label partitions in the fixed examples. The single-table conclusion leaves room for different tables between different column pairs. [Proof and hypotheses](Ramsey-edge-specific-compositions.pdf) · [Lean lemmas](RamseyEdgeRules.lean) · [Finite partition checker](check_edge_rules.py)

The public files also include the sevenfold inequality M_(2q) ≥ 7 M_q for q ≥ 3, where M_q = R(q+1,q+1) − 1. These results concern structured constructions. The existence and value of the unrestricted diagonal Ramsey limit remain open in this work. [Sevenfold construction](RamseySevenfold.lean)
