---
id: harish_chandra.finite_open_cover
title: Finitely many translates of an identity neighbourhood
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.orbital_differential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteOpenCover
  declarations:
  - Langlands.HarishChandra.Orbit.principal_cover
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finitely many translates of an identity neighbourhood

**Lemma.** Let $`K`$ be an affine group, $`t\in\mathcal O(K)`$ with $`t(1)=1`$. There exists a finite subset $`F\subseteq K`$ such that for every $`k\in K`$ one has $`t(g^{-1}k)\ne0`$ for some $`g\in F`$.

**Proof.** All right translates $`x\mapsto t(xk)`$ lie in a common finite-dimensional subspace of functions. Choose a finite set of evaluations $`x=g^{-1}`$ spanning all evaluations on this subspace. The right translate associated to $`k`$ has value one at $`k^{-1}`$, so one of the chosen evaluations is nonzero on it. $`\square`$
