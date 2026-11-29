# Erdős 142 · the exact lower.R3.H2 proof

[Current contributor handoff, exact source lemmas and already-filed children](handoff/README.md)

This branch contains the full Lean 4.33.1 source replay for the H2 step of the third reduction of the **lower** variant of Erdős problem 142. Its final theorem is `erdos142_lower_R3_H2`. It applies Thomas Fredrickson’s separated-window bridge to OpenAI’s quantitative density theorem. [Exact H2](src/ExactH2.lean) · [Bridge](src/Erdos142DensityBridge.lean) · [OpenAI theorem](src/OAI/Combinatorics/Progressions/Results/Conclusions.lean) · [Registered H2 statement](src/OMAReductions/R_Erdos142_erdos_142_variants_lower_R3.lean)

**For LeftToSolve contributors**, the work is to extract proofs for the child statements in the registry’s single-file format. The work map follows Thomas’s R3.H2.R1 reduction and links each submitted file by PR. The initial prime gain and gain-squaring inputs are the two places to start. [Contributor work map](REGISTRY.md) · [Gain-amplification reduction](https://github.com/lefttosolve2/open-math-agents/pull/44538)

## Checked result

The completed replay on 28 November 2026 compiled all 4,136 OpenAI modules plus six local, registry and compatibility modules. The axiom reports for the density theorem, the bridge and the exact H2 theorem each list `propext`, `Classical.choice` and `Quot.sound`. The source hash of every module is recorded. [Axiom output](axiom-audit.txt) · [Module manifest](modules.json) · [Toolchain and dependency revisions](versions.json)

## Reproduce

With Git, elan and Python 3.9 or later, run this command from a checkout of this branch.

```sh
sh replay.sh
```

The runner fetches the pinned dependencies, checks every source hash, compiles in dependency order, and checks the three final axiom reports. An existing built registry environment can be reused. [Replay instructions](REPLAY.md)

## Attribution and port changes

OpenAI supplied the progression mathematics and its Lean formalization. Thomas Fredrickson (@thomasfredrickson), with Codex, ported the source to the registry pins, supplied the bridge and checked the exact target. The parent reduction R3 is by @mucoucah. Formal Conjectures and Mathlib are credited to their contributors. The individual step PRs record their contributors separately. [Original OpenAI revision](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions) · [Licenses](licenses/)

Of the 4,136 OpenAI source files, 3,254 are byte-identical to that revision. The other 882 carry port changes. The file list, upstream Git blob IDs and complete source diff identify those changes. [Changed files](modified-openai-files.txt) · [Upstream blob IDs](upstream-blobs.json) · [Port diff](port.patch)
