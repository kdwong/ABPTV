---
id: harish_chandra.generic_specialization
title: A nonzero specialization from pointwise generic morphisms
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.rational_induction
- harish_chandra.specialize_induction
- harish_chandra.exceptional_values
- harish_chandra.regular_specialization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.GenericSpecialization
  declarations:
  - Langlands.HarishChandra.Parabolic.generic_specialization
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A nonzero specialization from pointwise generic morphisms

**Theorem.** Let $`V`$ be the common compact realization of two normalized parabolic inductions varying along the same affine complex line. Assume the compact restriction and evaluation hypotheses of [[node:harish_chandra.specialize_induction|the line specialization theorem]]. Let $`S`$ be an infinite subset of the line and let $`x\notin S`$. Suppose the source at $`x`$ is finitely generated over the enveloping algebra. Suppose that, for every $`z\in S`$, the source is irreducible and there exists a nonzero morphism from the source to the target at $`z`$.

Then there is a nonzero morphism at $`x`$ which is a [[node:harish_chandra.regular_specialization|regular specialization]] along $`S`$ for the polynomial functions on the line.

**Proof.** Choose such a morphism $`A_z`$ independently at each point of $`S`$. Choose $`z_0\in S`$ and a coefficient $`c(z)=\ell(A_zv)`$ nonzero at $`z_0`$. Then $`v\ne0`$, so $`A_zv\ne0`$ on $`S`$ by simplicity of the source. The vectors $`A_zv`$ lie in a fixed finite-dimensional space. By [[node:harish_chandra.rational_induction|rationality of coefficient ratios]] and [[node:harish_chandra.exceptional_values|the finite exceptional set lemma]], $`c`$ vanishes at only finitely many points of $`S`$. Apply the line specialization theorem on the complement. The resulting scalar multiple of $`A_z`$ has a nonzero specialization at $`x`$. Since the omitted set is finite and does not contain $`x`$, all these regular values still hold along $`S`$. $`\square`$
