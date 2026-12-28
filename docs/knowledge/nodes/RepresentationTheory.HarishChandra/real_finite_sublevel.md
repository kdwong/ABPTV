---
id: harish_chandra.real_finite_sublevel
title: Finiteness of the bounded compact spectrum by averaging
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_spectral_test
- harish_chandra.compact_eigen_average
- harish_chandra.compact_positive
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.RealFiniteSublevel
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.finite_sublevel
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finiteness of the bounded compact spectrum by averaging

**Theorem.** Let $`V`$ be an algebraic pair module, $`K_0`$ a compact real form with compact directions transforming orthogonally under $`K`$, and $`q:V\to E`$ a linear map with $`E`$ finite dimensional. Assume that $`q(\rho(k)v)=0`$ for all $`k\in K`$ implies $`v=0`$. For every real $`b`$ the sum of all eigenspaces of the compact Casimir of real eigenvalues $`c\le b`$ is finite dimensional.

**Proof.** The compact real form gives the positive scalar products. The preceding averaging lemma produces the compact finite tests for all linear forms. Apply the proposition on the bounded Casimir spectrum. $`\square`$
