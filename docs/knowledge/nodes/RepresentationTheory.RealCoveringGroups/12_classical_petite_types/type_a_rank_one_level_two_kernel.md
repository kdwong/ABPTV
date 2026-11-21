---
id: unitary_shimura.type_a_rank_one_level_two_kernel
title: The exceptional rank-one kernel on the spherical level-two weights
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.linear_pseudospherical_criteria
- unitary_shimura.pseudospherical_rank_one_weight_coefficients
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeARankOneLevelTwoKernel
  declarations:
  - Langlands.RealCoveringGroups.evenSineKernel_weight_two_integrals
  - Langlands.RealCoveringGroups.bijective_evenSineKernel_convolution_of_level_two
verification:
  alignment: pending
---

# The exceptional rank-one kernel on the spherical level-two weights

For $m\in\mathbb N$, let $M_m=\int_0^\pi\sin(t)^{2m}\,dt$.
In the compact integral at the rank-one parameter $2m+1$, the scalar
on a rotation weight $k$ before the quarter rotation is
$\int_0^\pi\sin(t)^{2m}e^{ikt}\,dt$.

**Proposition.** The scalars at $k=2$ and $k=-2$ both equal
$-mM_m/(m+1)$. For $m>0$, the corresponding integral operator is
bijective on every finite-dimensional compact representation whose
restriction to the rotation circle has weights in $\{0,2,-2\}$.

**Proof.** The integral of the sine term vanishes under the substitution
$t\mapsto\pi-t$. The Cartan integral identity with the constant
function one gives
$$
(2m+2)\int_0^\pi\sin(t)^{2m}\cos(2t)\,dt=-2mM_m.
$$
The weight-zero scalar equals $M_m>0$. On the direct sum of the
weight $2$ and $-2$ spaces the integral operator acts by
$-mM_m/(m+1)$. Both scalars are nonzero for $m>0$, so their inverses
give the inverse operator. $\square$

[Vogan, Lemma 13.3](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf)
