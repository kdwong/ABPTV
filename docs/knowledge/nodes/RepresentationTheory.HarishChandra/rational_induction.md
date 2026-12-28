---
id: harish_chandra.rational_induction
title: Rational normalization of intertwiners of parabolic induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.affine_induction
- harish_chandra.simple_parameter
- harish_chandra.rational_intertwiner
- harish_chandra.compact_restriction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Normalization.RationalInduction
  declarations:
  - Langlands.HarishChandra.Parabolic.rational_induction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Rational normalization of intertwiners of parabolic induction

**Theorem.** Fix two parabolics with common Levi, inducing module
$`E`$ and compact realization $`V`$. Let the inducing character depend
affinely on a finite dimensional complex parameter $`z\in\Omega`$.
Assume both parabolics satisfy the hypotheses for
[[node:harish_chandra.affine_induction|affine induction]], with common
compact action and evaluation. Assume the compact Levi is reductive,
its inclusion algebraic, evaluation intertwines that subgroup and
$`E`$ has finite multiplicities. Let $`A_z`$ be any family of simultaneous
intertwiners for $`z\in S\subseteq\Omega`$, extended by zero outside
$`S`$ if necessary. Suppose the source is simple at $`z_0\in S`$, and
choose $`u\in V`$, $`f\in V^*`$ with $`f(A_{z_0}u)\ne0`$. Then for every
$`v\in V`$, $`g\in V^*`$ there are polynomial functions $`p,q`$ on $`\Omega`$
such that $`p(z_0)\ne0`$ and

$$
          p(z)g(A_z v)=q(z) f(A_z u)\qquad (z\in S).
$$

Thus division by a single nonzero coefficient gives rational matrix
coefficients wherever the denominators are nonzero.

**Proof.** Evaluation gives
[[node:harish_chandra.compact_restriction|admissibility]]. The operator
$`A_{z_0}`$ is bijective by
[[node:harish_chandra.simple_parameter|simplicity of the source]].
Use this compact isomorphism to compare the two actions at $`z_0`$.
The coefficients of every product of the compact and infinitesimal
operators are polynomial. Apply
[[node:harish_chandra.rational_intertwiner|the theorem on ratios]].
$`\square`$

For linear real reductive groups satisfying the hypotheses in
[D. Renard, Theorem 1.1](https://hrcak.srce.hr/en/file/470069),
a generic parameter in the full space of unramified twists gives
an irreducible induced representation. Simplicity at one parameter
is an explicit hypothesis of the theorem above.
