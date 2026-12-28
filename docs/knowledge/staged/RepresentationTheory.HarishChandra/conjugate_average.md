---
id: harish_chandra.conjugate_average
title: The average of an endomorphism in a finite-dimensional rational module
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_orbits
- harish_chandra.regular_functions
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.ConjugateAverage
  declarations:
  - Langlands.HarishChandra.conjugate_average
---

# The average of an endomorphism in a finite-dimensional rational module

**Lemma.** Let $`G`$ be a complex affine group, $`(\rho,V)`$ a
finite-dimensional rational module, $`P`$ an endomorphism of $`V`$ and
$`m`$ a linear functional on $`\mathbb C[G]`$. There is an endomorphism
$`T`$ of $`V`$ for which

$$
\ell(Tv)=m\big(k\mapsto\ell(\rho(k)P\rho(k^{-1})v)\big)
$$

for all $`v\in V`$ and $`\ell\in V^*`$. The coefficient on the right
is regular.

**Proof.** The function $`k\mapsto P\rho(k)v`$ is regular.
Use inverse translation and then inversion to obtain regularity
of the indicated coefficient. It depends bilinearly on $`v,\ell`$
by separation of regular functions on complex points. Apply $`m`$
and identify $`V^{**}`$ with $`V`$. $`\square`$
