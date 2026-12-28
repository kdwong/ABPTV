---
id: harish_chandra.finite_samples
title: Finitely many evaluations for all infinitesimally stable sets
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.finite_open_cover
- harish_chandra.uniform_denominator
- harish_chandra.differentiated_coefficient
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteSamples
  declarations:
  - Langlands.HarishChandra.Orbit.finite_samples
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finitely many evaluations for all infinitesimally stable sets

**Proposition.** Suppose $`\rho`$ is a rational representation of an affine group $`K`$. There exists a finite subset $`F\subseteq K`$ such that the following assertion holds for every subset $`S`$ stable under the differentiated action and every linear map $`q`$ to a complex vector space. If $`q(\rho(g)S)=0`$ for all $`g\in F`$, then $`q(\rho(k)S)=0`$ for all $`k\in K`$.

**Proof.** Let $`t`$ define the common neighbourhood of the identity of the uniform denominator proposition. Choose $`F`$ giving a finite cover by translates of this neighbourhood. For $`g\in F`$ and a linear form $`\ell`$ on the target of $`q`$, consider the functions $`a_v(x)=\ell(q(\rho(gx)v))`$ with $`v\in S`$. They vanish at $`1`$ and form a set closed under all invariant derivatives. Hence $`ta_v=0`$. Given $`k`$, take $`g`$ with $`t(g^{-1}k)\ne0`$ and evaluate at $`g^{-1}k`$. Varying $`\ell`$ gives the assertion. $`\square`$
