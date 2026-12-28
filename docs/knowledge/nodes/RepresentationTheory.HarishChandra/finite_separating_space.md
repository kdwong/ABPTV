---
id: harish_chandra.finite_separating_space
title: A finite subspace separating a finite-dimensional family of forms
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.dual_separation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.FiniteSeparatingSpace
  declarations:
  - Langlands.HarishChandra.Casimir.finite_separating_space
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A finite subspace separating a finite-dimensional family of forms

**Lemma.** Given a complex vector space $`V`$ and a finite-dimensional subspace $`F\subseteq V^*`$, there is a finite-dimensional subspace $`L\subseteq V`$ such that the restriction map $`F\to L^*`$ is injective.

**Proof.** Let $`T:V\to F^*`$ denote evaluation. Take a linear section of $`T`$ over its image, and let $`L`$ be the image of this section. If a member of $`F`$ vanishes on $`L`$ it vanishes on $`V`$, since $`T(L)=T(V)`$. $`\square`$
