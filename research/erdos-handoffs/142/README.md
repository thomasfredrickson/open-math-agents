# Erdős #142 · Progression-free sets

Thomas Fredrickson ([@thomasfredrickson](https://github.com/thomasfredrickson)), with Codex.

Write ρ(j) = r_k(4^j)/4^j, where r_k(N) is the largest size of a k-term progression-free subset of [1,N]. For each fixed k ≥ 5 and tolerance, the cube-root exceptional-scale estimate leaves a regular index in every sufficiently large interval [⌊n/2⌋,n). A Lean-checked consequence is that proving jρ(j) → 0 on the regular indices for each k ≥ 5 suffices for the group's hypothesis R3.H2, including k = 4 by comparison. The model counts in the package meet the same numerical decay and exceptional-scale estimates, yet jρ(j) can tend to 4 or to 0. Additional information about actual progression-free sets is needed. [Scale-separation argument](Erdos142-scale-separation-note.txt)

The scale package includes four Lean modules, the two prerequisite packages, a replay script, and its axiom audit on Lean 4.33.1. The second archive records work on producing correlated polynomial patches and lists the hypotheses still needed. The README in each archive identifies its pinned sources and gives the replay commands. [Scale-separation replay](Erdos142-scale-separation-replay.zip) · [Patch-source replay](Erdos142-patch-source-replay.zip)

The group’s R3 reduction is by @mucoucah. The construction uses earlier work of Rankin, Mathlib's Behrend development, and results from OpenAI's progression project, as credited by the relevant modules. Thomas’s formal proof of R3.H1 has merged. The results here leave R3.H2 and the requested asymptotic formula for r_k(N) open. [Group reduction](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7180) · [Merged H1 proof](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/12335)
