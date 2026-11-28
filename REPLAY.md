# Replay the exact R3.H2 theorem

From the root of this proof branch, run the following command on Linux or macOS with Git, elan and Python 3.9 or newer installed.

```sh
sh replay.sh
```

The first run downloads Lean 4.33.1, the pinned Formal Conjectures checkout, and its Mathlib cache. Lake builds the Formal Conjectures utilities. The replay then verifies the source hashes in `modules.json` and compiles 4,142 modules into a fresh `.replay/build/lib`, including all 4,136 files in the OpenAI import closure. The pinned revisions are in [versions.json](versions.json).

The last module checks the exact statement in [src/ExactH2.lean](src/ExactH2.lean). A successful run reports the axioms of the OpenAI density theorem, Thomas Fredrickson’s bridge, and `erdos142_lower_R3_H2`. The reported axioms in the original run were `propext`, `Classical.choice`, and `Quot.sound` for each. The per-module logs from your run are in `.replay/build/logs`. [Recorded axiom reports](axiom-audit.txt)

The default is four single-threaded Lean workers. The original Mac replay took about two hours including port repairs. Its compiled proof objects occupied about 5.6 GiB, in addition to the toolchain and dependencies. On a machine with less memory, run `REPLAY_JOBS=1 sh replay.sh`. For another run, set `BUILD_DIR` to a new empty directory. To reuse an existing built checkout of the pinned Formal Conjectures and Mathlib revisions, set `FC_CHECKOUT` to that checkout. It must include the Mathlib cache and a build of `FormalConjecturesUtil`.

To contribute a registry-sized piece, use the exact parent statement and imports in the relevant LeftToSolve pull request and run the registry checker on the resulting one-file submission.
