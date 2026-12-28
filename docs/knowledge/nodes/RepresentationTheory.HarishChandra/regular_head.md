---
id: harish_chandra.regular_head
title: Regular specialization in a parameter space of arbitrary dimension
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.standard_ratios
- harish_chandra.regular_denominator
- harish_chandra.regular_specialization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularHead
  declarations:
  - Langlands.HarishChandra.regular_head
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Regular specialization in a parameter space of arbitrary dimension

Consider polynomial families of simultaneous actions with
the same admissible compact module. At $`x`$ suppose a morphism
$`L`$ spans the morphism space, has greatest proper kernel and
least nonzero image. On $`S`$ away from $`x`$ assume there is an
injective morphism at each parameter. Then $`L`$ is a regular
specialization on $`S`$ at $`x`$.

**Proof.** Choose arbitrary such morphisms $`A_z`$ and put $`A_x=L`$.
Fix $`u,f`$ with $`f(Lu)\ne0`$. Normalize by $`f(Lu)/f(A_z u)`$
away from the zeros of the denominator and take the zero
map at its zeros. No $`A_z u`$ vanishes. Apply regularity of
coefficient ratios and the common denominator lemma to
these vectors in a finite-dimensional compact subspace.
$`\square`$
