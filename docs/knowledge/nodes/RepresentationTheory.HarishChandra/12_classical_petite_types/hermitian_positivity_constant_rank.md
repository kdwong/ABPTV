---
id: unitary_shimura.hermitian_positivity_constant_rank
title: Positive semidefiniteness in a continuous Hermitian family of constant rank
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianPositivityConstantRank
  declarations:
  - Langlands.RealCoveringGroups.isClopen_posSemidef_of_continuous_of_rank_eq
  - Langlands.RealCoveringGroups.posSemidef_of_continuous_of_rank_eq
verification:
  alignment: pending
---

# Positive semidefiniteness in a continuous Hermitian family of constant rank

**Proposition.** Let $`X`$ be a topological space and let $`A(x)`$, $`x\in X`$,
be a continuous family of complex Hermitian matrices of constant rank.
The set of $`x`$ for which $`A(x)`$ is positive semidefinite is both open
and closed. In particular, if $`X`$ is connected and $`A(x_0)`$ is positive
semidefinite at one point $`x_0`$, then every $`A(x)`$ is positive semidefinite.

**Proof.** For each vector $`v`$, the condition $`v^*A(x)v\geq 0`$ is
closed, so their intersection is closed. Suppose $`A(x_0)`$ is positive
semidefinite and choose a complex vector space complement $`E`$ to its
kernel. The form is positive definite on $`E`$, because a vector of
zero quadratic value for a positive semidefinite matrix belongs to
its kernel. By continuity on the compact unit sphere in $`E`$, the
restriction of $`A(x)`$ to $`E`$ is positive definite for $`x`$ in some
neighborhood of $`x_0`$.

For such $`x`$, the linear map $`A(x)|_E`$ into the ambient space is
injective. Its image has dimension $`\dim E=\mathrm{rank}\thinspace A(x_0) =\mathrm{rank}\thinspace A(x)`$ and hence equals the full image of $`A(x)`$.
Each vector $`v`$ therefore admits a representative $`w\in E`$ with
$`v-w\in\ker A(x)`$. As $`A(x)`$ is Hermitian, this equality modulo
the kernel implies $`v^*A(x)v=w^*A(x)w\geq 0`$. Thus the locus is
open. Connectedness gives the last assertion. $`\square`$

[Vogan, proof of Proposition 13.11](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=41).
