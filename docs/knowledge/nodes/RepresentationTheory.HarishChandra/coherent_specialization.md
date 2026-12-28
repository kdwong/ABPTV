---
id: harish_chandra.coherent_specialization
title: Simultaneous normalization of all increasing products
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_paths
- harish_chandra.regular_normalization
- harish_chandra.regular_minors
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Normalization.CoherentSpecialization
  declarations:
  - Langlands.HarishChandra.IsRegularSpecialization.coherent
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Simultaneous normalization of all increasing products

**Theorem.** Let $`r`$ be an oriented adjacency relation on $`I`$, and write $`i\preceq j`$ if there exists a finite oriented string from $`i`$ to $`j`$, possibly empty. Suppose $`p\preceq i\preceq q`$ for every $`i\in I`$. Consider families $`V_{i,z}`$ for one algebraic pair with fixed rational admissible compact actions. Assume $`x`$ belongs to the Zariski closure of $`S`$ for the given algebra of functions and all $`V_{i,z}`$ are irreducible for $`z\in S`$. Fix the nilradical operators, grading and ordinary transpose weight at $`x`$.

Suppose the space of corresponding ordinary eigenforms on $`V_{q,x}`$ is nonzero. Assume each adjacent pair admits a regular specialization whose pullback is injective on those eigenforms. There exist nonzero regular specializations $`B_{ji}:V_{i,x}\to V_{j,x}`$ for $`i\preceq j`$ inducing injections by pullback such that

$$
 B_{ii}=1,\qquad B_{ki}=B_{kj}B_{ji}\qquad(i\preceq j\preceq k).
$$

Every regular specialization on such a pair is a unique scalar multiple of $`B_{ji}`$.

**Proof.** By [[node:harish_chandra.regular_paths|propagation along strings]] every vertex has nonzero eigenforms, and one can choose $`F_i:V_{p,x}\to V_{i,x}`$ regular with injective pullback. For $`i\preceq j`$ apply [[node:harish_chandra.regular_normalization|uniqueness of the scalar normalization]] to prescribe $`B_{ji}F_i=F_j`$. The identity has this property for $`i=j`$. The composite $`B_{kj}B_{ji}`$ has it for $`(i,k)`$, since regularity and injectivity are preserved by composition. Uniqueness gives both identities. Finally use [[node:harish_chandra.regular_minors|proportionality]] and $`B_{ji}\ne0`$. $`\square`$
