# Recovering partitions from folded heights · v1.0.1

Bowen Zuo and Xiaojuan Luo · East China University of Science and Technology

The input is an explicit d × d matrix of positive integers encoded in binary, with d ≥ 1. Our algorithm decides whether its fibre is empty or a singleton. It constructs a polynomial-size description with one valid record per preimage and enumerates all arm and leg pairs in binary, without repetitions, using polynomial space and polynomial delay. The dimension can vary and the heights need not be monotone. Delay covers the first and final calls and the empty case.

In an early unpublished draft (private correspondence), Schneider and Tasnim asked which square plane partitions arise and which partitions fold to a prescribed one. This revision clarifies the input and adds an introductory example. The theorem and Lean proofs are unchanged. Version 1.0.1 covers the manuscript, repository and distribution archive. The Lean package `fold72` stays at 1.0.0 because its sources are unchanged. The fibre algorithm does not supply a generating function or a polynomial-time counting algorithm.

[Paper](https://github.com/AlexZander-666/inverse-folded-heights/blob/255ca4b3035545bce612d4e9adb9ec8ad30994c8/paper/fibres.pdf) · [LaTeX](https://github.com/AlexZander-666/inverse-folded-heights/blob/255ca4b3035545bce612d4e9adb9ec8ad30994c8/paper/fibres.tex) · [Original folding convention](https://arxiv.org/abs/2612.31666v1)

The Lean theorem **Fold72.verifiedFibre** proves **Fold72.FibreSpecification**. The formal bounds use the indexed storage and arithmetic model in Sections 5 and 7. The paper explains the bit operations implementing this model. The checks do not bound the runtime of a specific interpreter.

- [Proof at source revision 255ca4b3035545bce612d4e9adb9ec8ad30994c8](https://github.com/AlexZander-666/inverse-folded-heights/blob/255ca4b3035545bce612d4e9adb9ec8ad30994c8/lean/VerifiedFibre.lean)
- [Exact statement](https://github.com/AlexZander-666/inverse-folded-heights/blob/255ca4b3035545bce612d4e9adb9ec8ad30994c8/lean/FibreTarget.lean)
- [Clean verification at evidence revision e2849103ff6048b239b0c3a9687a71488257846c](https://github.com/AlexZander-666/inverse-folded-heights/blob/e2849103ff6048b239b0c3a9687a71488257846c/verification/run.json)
- [Types and axioms](https://github.com/AlexZander-666/inverse-folded-heights/blob/e2849103ff6048b239b0c3a9687a71488257846c/verification/types.log) · [Kernel replay](https://github.com/AlexZander-666/inverse-folded-heights/blob/e2849103ff6048b239b0c3a9687a71488257846c/verification/kernel.log)

- Repository edition `github:AlexZander-666/inverse-folded-heights:v1.0.1`
- Release edition `github-release:AlexZander-666/inverse-folded-heights:v1.0.1`
- Claim `folded-height-fibres`

Bowen Zuo provided the ideas, decisions and methods. AI assisted with coding and preparation of the manuscript. Xiaojuan Luo supervised the research direction.
