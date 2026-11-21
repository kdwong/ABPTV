---
id: unitary_shimura.type_a_two_block_radical_conjugation
title: Conjugation of the rectangular unipotent radical
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_two_block_levi
- unitary_shimura.type_a_two_block_parabolic_radical
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoBlockRadicalConjugation
  declarations:
  - Langlands.RealCoveringGroups.typeATwoBlockRadicalLinearEquiv
  - Langlands.RealCoveringGroups.det_typeATwoBlockRadicalLinearEquiv
  - Langlands.RealCoveringGroups.typeATwoBlockRadicalLinearEquiv_mul
verification:
  alignment: pending
---

# Conjugation of the rectangular unipotent radical

**Proposition.** Let $J=J_1\sqcup J_2$ be the given coordinate
partition, and give the two blocks cocharacter weights one and
zero, respectively. Write $N$ for the kernel of the Levi projection.
Let $s(a,d)$ be the Levi element with invertible diagonal blocks
$(a,d)$, and let $u(X)$ be the element of $N$ corresponding to
$X\in\operatorname{Mat}_{J_1,J_2}(\mathbb R)$. Then
$$
s(a,d)u(X)=u(aXd^{-1})s(a,d).
$$
The linear automorphism $T_{a,d}:X\mapsto aXd^{-1}$ of the
rectangular matrix space satisfies
$$
\det T_{a,d}=(\det a)^{|J_2|}(\det d^{-1})^{|J_1|}.
$$

**Proof.** In the block coordinates, both sides of the first equality
have diagonal blocks $a,d$, lower-left block zero, and upper-right
block $aX$. The inverse linear automorphism is
$X\mapsto a^{-1}Xd$. For each $k\in J_1$ and $\ell\in J_2$, let
$E_{k\ell}$ be the rectangular matrix with entry one at $(k,\ell)$
and zero elsewhere. The $(i,j)$ entry of $T_{a,d}(E_{k\ell})$
is $a_{ik}(d^{-1})_{\ell j}$. Thus the representing matrix in this
basis is $a\otimes(d^{-1})^{\mathsf T}$. The determinant formula
follows from the determinant of a Kronecker product and invariance
of the determinant under transposition. $\square$
