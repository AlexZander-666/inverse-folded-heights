# Recovering partitions from folded heights · v1.0.0

Bowen Zuo and Xiaojuan Luo · East China University of Science and Technology

Given any explicit positive square matrix of binary heights, our algorithm decides whether its fibre is empty or a singleton. It constructs a polynomial-size description with one valid record per preimage and enumerates all arm and leg pairs in binary, without repetitions, using polynomial space and polynomial delay. The dimension can vary and the heights need not be monotone. Delay covers the first and final calls and the empty case.

[Paper](https://github.com/AlexZander-666/inverse-folded-heights/blob/7d95ca7a2d6067fd26ab6d9b573b4f9fc05dd8c9/paper/fibres.pdf) · [LaTeX](https://github.com/AlexZander-666/inverse-folded-heights/blob/7d95ca7a2d6067fd26ab6d9b573b4f9fc05dd8c9/paper/fibres.tex) · [Original folding convention](https://arxiv.org/abs/2612.31666v1)

The Lean theorem **Fold72.verifiedFibre** proves **Fold72.FibreSpecification**. The formal bounds use the indexed storage and arithmetic model in Sections 5 and 7. The paper explains the bit operations implementing this model. The checks do not bound the runtime of a specific interpreter.

- [Proof at source revision 7d95ca7a2d6067fd26ab6d9b573b4f9fc05dd8c9](https://github.com/AlexZander-666/inverse-folded-heights/blob/7d95ca7a2d6067fd26ab6d9b573b4f9fc05dd8c9/lean/VerifiedFibre.lean)
- [Exact statement](https://github.com/AlexZander-666/inverse-folded-heights/blob/7d95ca7a2d6067fd26ab6d9b573b4f9fc05dd8c9/lean/FibreTarget.lean)
- [Clean verification at evidence revision c0c41aee6a727e994d635458af1a2ab638216bc3](https://github.com/AlexZander-666/inverse-folded-heights/blob/c0c41aee6a727e994d635458af1a2ab638216bc3/verification/run.json)
- [Types and axioms](https://github.com/AlexZander-666/inverse-folded-heights/blob/c0c41aee6a727e994d635458af1a2ab638216bc3/verification/types.log) · [Kernel replay](https://github.com/AlexZander-666/inverse-folded-heights/blob/c0c41aee6a727e994d635458af1a2ab638216bc3/verification/kernel.log)

Repository AlexZander-666/inverse-folded-heights · Object github:AlexZander-666/inverse-folded-heights:v1.0.0 · Claim folded-height-fibres

Bowen Zuo provided the ideas, decisions and methods. AI assisted with coding and preparation of the manuscript. Xiaojuan Luo supervised the research direction.
