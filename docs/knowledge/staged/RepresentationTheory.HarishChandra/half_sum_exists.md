---
id: harish_chandra.half_sum_exists
title: Existence and uniqueness of the real half-trace weight
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.nilradical_half_sum
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.HalfSumExists
  declarations:
  - Langlands.HarishChandra.Parabolic.exists_unique_half_sum
---

# Existence and uniqueness of the real half-trace weight

**Lemma.** Let $`V`$ be the span of $`N`$ in a finite-dimensional
complex Lie algebra, and $`Z_y`$ a family indexed by the real
dual of a real vector space $`X`$. Suppose that $`V`$ has a spanning
family of vectors $`v`$ satisfying
$`[Z_y,v]=y(\gamma_v)v`$ for all $`y`$, with $`\gamma_v\in X`$.
There exists a unique $`\rho\in X`$ such that

$$
 y(\rho)=\tfrac12\mathrm{tr}(\mathrm{ad}Z_y|_V)
$$

for all $`y`$.

**Proof.** Take a basis from the indicated family and let $`\rho`$
be half the sum of the corresponding weights. In that basis the
action is diagonal with the stated entries. For uniqueness,
the restricted endomorphism is determined on every vector, and
real linear functionals separate points. The empty basis gives
zero. $`\square`$
