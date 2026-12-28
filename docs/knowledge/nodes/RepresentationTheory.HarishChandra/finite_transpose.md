---
id: harish_chandra.finite_transpose
title: Transposition to and from the finite contragredient
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.tensor_dual
- harish_chandra.simple_socle
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Duality.FiniteTranspose
  declarations:
  - Langlands.HarishChandra.rational_finite_dual
  - Langlands.HarishChandra.finite_transpose
  - Langlands.HarishChandra.finite_transpose_back
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Transposition to and from the finite contragredient

**Lemma.** If $`U`$ is a finite-dimensional rational representation
of $`K`$, its full dual $`U^*`$ is rational.

**Proof.** Every element of $`U^*`$ is finite for the compact action.
Apply rationality of the [[node:harish_chandra.tensor_dual|finite dual]].
$`\square`$

**Proposition.** Let $`i\colon H\to K`$ be a homomorphism, let $`E`$ be
an $`H`$-module and $`U`$ a finite-dimensional $`K`$-module.
Every $`H`$-map $`b\colon E\to U`$ has a transpose $`U^*\to E^\vee`$.
If $`E`$ is an admissible algebraic module for a Harish-Chandra pair
with group $`H`$, each $`H`$-map $`b\colon E^\vee\to U`$ likewise gives an
$`H`$-map $`a\colon U^*\to E`$ satisfying $`f(a\phi)=\phi(bf)`$ for all
$`f\in E^\vee`$ and $`\phi\in U^*`$.

**Proof.** The transpose is equivariant because the dual actions use
the inverse group element. Its range is a finite-dimensional invariant
space, hence lies in the finite contragredient. Apply the first assertion
to $`E^\vee`$ in the second case and use
[[node:harish_chandra.simple_socle|surjectivity of evaluation on the finite
double dual]]. Uniqueness of each representing vector gives linearity
and equivariance. $`\square`$
