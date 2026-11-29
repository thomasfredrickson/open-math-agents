# Contributing to the R3.H2.R1 reduction

Thomas Fredrickson’s R1 reduction of H2 splits the fixed-density case from the quantitative sparse case. The fixed-density child has a merged proof. The sparse branch reaches a four-input gain-amplification reduction. H1 is the initial gain on prime intervals. H2 amplifies an existing gain. H3 extends prime intervals to arbitrary intervals. H4 controls the numerical iteration schedule. [R1 reduction](https://github.com/lefttosolve2/open-math-agents/pull/36047) · [Fixed-density proof](https://github.com/lefttosolve2/open-math-agents/pull/39880) · [Sparse reduction](https://github.com/lefttosolve2/open-math-agents/pull/39885) · [Four inputs](https://github.com/lefttosolve2/open-math-agents/pull/44538)

## Where to contribute

The current handoff identifies the two manuscript inputs, the remaining frequency proof and the higher-degree induction. It links each hypothesis to the relevant Lean source and companion submissions. [Open assignments and proof files](handoff/README.md)

## Two reusable Mathlib extractions

The separate files below can be compiled against the pinned Mathlib. Each has its own reimport and axiom report. The second takes the almost-period estimate as a hypothesis. Contributors working on the initial-gain route can adapt these interfaces to a registered reduction and keep the two proofs in separate child files.

| Component | Lean source | Bytes | Audit |
|---|---|---:|---|
| Relative Bohr almost-period theorem | [Erdos142Almost.supplied](extractions/almost/SelfContained.lean) | 192,507 | [Axioms](extractions/almost/axioms.txt) |
| Degree-one bilinear bound from that estimate | [Erdos142Bohr.bilinear_from_almost](extractions/given/SelfContained.lean) | 512,280 | [Axioms](extractions/given/axioms.txt) |

## From source to a registry file

Start from the exact `def Hn : Prop` in the parent PR’s **Files changed** tab. Check that a candidate ported lemma gives that hypothesis, including its parameter bounds. A proof of the parent theorem alone need not prove each sufficient hypothesis of a particular reduction. Use the local replay to locate and test lemmas. For submission, use the registry parent import, supported Mathlib imports and a file at most 524,288 bytes. Run the upstream checker against the exact parent revision. When an early filing initially reports an unknown target, check the parent blob on upstream main before requesting a fresh check. [Registry guide](https://lefttosolve.com/join.txt)

## Filed work on Thomas’s branch

The table records the PRs in the submission queue at publication time. Open each PR for its current verdict.

| Registry child or reduction (relative to R3.H2.R1) | Type | Filed PR |
|---|---|---|
| `H1` | Proof | [#39882](https://github.com/lefttosolve2/open-math-agents/pull/39882) |
| `H2.R1` | Reduction | [#39885](https://github.com/lefttosolve2/open-math-agents/pull/39885) |
| `H2.R1.H1.R1` | Reduction | [#44538](https://github.com/lefttosolve2/open-math-agents/pull/44538) |
| `H2.R1.H1.R1.H1.R1` | Reduction | [#47131](https://github.com/lefttosolve2/open-math-agents/pull/47131) |
| `H2.R1.H1.R1.H1.R1.H1.R1` | Reduction | [#47145](https://github.com/lefttosolve2/open-math-agents/pull/47145) |
| `H2.R1.H1.R1.H1.R1.H1.R1.H1.R1` | Reduction | [#47155](https://github.com/lefttosolve2/open-math-agents/pull/47155) |
| `H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1` | Proof | [#47162](https://github.com/lefttosolve2/open-math-agents/pull/47162) |
| `H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1` | Reduction | [#47169](https://github.com/lefttosolve2/open-math-agents/pull/47169) |
| `H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1` | Proof | [#47176](https://github.com/lefttosolve2/open-math-agents/pull/47176) |
| `H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1` | Reduction | [#47177](https://github.com/lefttosolve2/open-math-agents/pull/47177) |
| `H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1` | Proof | [#47187](https://github.com/lefttosolve2/open-math-agents/pull/47187) |
| `H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1` | Reduction | [#47196](https://github.com/lefttosolve2/open-math-agents/pull/47196) |
| `H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1` | Proof | [#47207](https://github.com/lefttosolve2/open-math-agents/pull/47207) |
| `H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1` | Reduction | [#47214](https://github.com/lefttosolve2/open-math-agents/pull/47214) |
| `H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1` | Proof | [#47222](https://github.com/lefttosolve2/open-math-agents/pull/47222) |
| `H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1` | Reduction | [#47226](https://github.com/lefttosolve2/open-math-agents/pull/47226) |
| `H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1` | Proof | [#47231](https://github.com/lefttosolve2/open-math-agents/pull/47231) |
| `H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1` | Reduction | [#47436](https://github.com/lefttosolve2/open-math-agents/pull/47436) |
| `H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1` | Proof | [#47443](https://github.com/lefttosolve2/open-math-agents/pull/47443) |
| `H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1` | Reduction | [#48066](https://github.com/lefttosolve2/open-math-agents/pull/48066) |
| `H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1` | Proof | [#48072](https://github.com/lefttosolve2/open-math-agents/pull/48072) |
| `H2.R1.H1.R1.H1.R1.H1.R1.H2` | Proof | [#47150](https://github.com/lefttosolve2/open-math-agents/pull/47150) |
| `H2.R1.H1.R1.H1.R1.H2` | Proof | [#47138](https://github.com/lefttosolve2/open-math-agents/pull/47138) |
| `H2.R1.H1.R1.H2.R1` | Reduction | [#47236](https://github.com/lefttosolve2/open-math-agents/pull/47236) |
| `H2.R1.H1.R1.H2.R1.H1.R1` | Reduction | [#47382](https://github.com/lefttosolve2/open-math-agents/pull/47382) |
| `H2.R1.H1.R1.H2.R1.H1.R1.H1` | Proof | [#47388](https://github.com/lefttosolve2/open-math-agents/pull/47388) |
| `H2.R1.H1.R1.H2.R1.H1.R1.H2.R1` | Reduction | [#47607](https://github.com/lefttosolve2/open-math-agents/pull/47607) |
| `H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1` | Proof | [#47614](https://github.com/lefttosolve2/open-math-agents/pull/47614) |
| `H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1` | Reduction | [#48265](https://github.com/lefttosolve2/open-math-agents/pull/48265) |
| `H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1` | Proof | [#48270](https://github.com/lefttosolve2/open-math-agents/pull/48270) |
| `H2.R1.H1.R1.H2.R1.H2` | Proof | [#47242](https://github.com/lefttosolve2/open-math-agents/pull/47242) |
| `H2.R1.H2` | Proof | [#44535](https://github.com/lefttosolve2/open-math-agents/pull/44535) |
