# Recovering partitions from folded heights

Bowen Zuo and Xiaojuan Luo, East China University of Science and Technology. Correspondence to Xiaojuan Luo (luoxj@ecust.edu.cn).

[Paper](paper/fibres.pdf) · [LaTeX](paper/fibres.tex) · [Statement](lean/FibreTarget.lean) · [Proof](lean/VerifiedFibre.lean)

The input is an explicit d × d matrix of positive integers encoded in binary, with d ≥ 1. The dimension can vary. The goal is to recover all pairs of nonnegative, weakly decreasing arm and leg vectors that yield those total heights. The input need not be monotone. The program decides emptiness and uniqueness, encodes the whole fibre and enumerates it with polynomial delay. Schneider and Tasnim asked about realizability and the fibres of square plane partitions in an early unpublished draft (private correspondence). The folding convention is that of [Schneider and Tasnim](https://arxiv.org/abs/2612.31666v1). The size aggregate in [Counting folded partitions](https://github.com/alvinhhh/solved-conjectures/blob/c162a4f8c8672a31d703ee29653b8dfe72ce4631/results/folded-partitions/PROOF.md) has a different output.

Version 1.0.1 covers the manuscript, repository and distribution archive. The Lean package `fold72` stays at 1.0.0 because its sources are unchanged.

## Reproduction

Use Bash, Git, GNU coreutils, Python 3.11 or newer, Lean 4.33.1 with Lake and leanchecker, and the Git revisions in [the lock](lean/lake-manifest.json). The verification script uses prebuilt external dependencies. With an existing read-only package directory containing exactly those checkouts and their build caches, set MATH_DEPS to its absolute path. Otherwise prepare the dependencies in lean/.lake/packages using the committed lock and the standard Mathlib cache. Do not run lake update. Run in a clean checkout with the specified toolchain binaries on PATH.

```sh
(cd lean && lake exe cache get)
bash verify.sh
```

Skip the first line when using MATH_DEPS. The script rebuilds every proof module from source sequentially. It checks Git pins, local source digests, declaration types and axiom output, replays the kernel for each module, compares the Lean bit strings to the test fixtures, and runs the four Python checks. The output directory check must be absent at startup. Compare check/types.log with verification/types.log at the corresponding evidence revision. The main mathematical proofs use no external computational certificate. The examples are diagnostics.

The input [[3,2],[2,1]] has three solutions. Changing its first entry to 6 gives none. See [the control](examples/check_first.py) and [the archive tests](examples/wire_check.py). The JSON interface uses binary strings.

## Scope and rights

The abstract charges and the indexed-array implementation argument are distinguished in Sections 5 and 7 of the paper. The proofs do not certify Python runtime or allocator behavior. Bowen Zuo provided the ideas, decisions and methods. AI assisted with coding and manuscript preparation. Xiaojuan Luo supervised the research direction.

Original source code and verification scripts are licensed under [Apache-2.0](LICENSE). The paper is copyright Bowen Zuo and Xiaojuan Luo. The code license does not cover the paper. External packages retain their respective licenses and are fetched separately.
