---
id: harish_chandra.finite_local_units
title: Finitely many vectors detect local units in finite length
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.operator_ideal
- harish_chandra.joint_chains
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.FiniteLocalUnits
  declarations:
  - Langlands.HarishChandra.finite_local_units
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finitely many vectors detect local units in finite length

**Proposition.** Let $`\pi`$ be a representation on $`V`$ satisfying both chain conditions on subrepresentations. There is a finite subset $`S\subset V`$ such that for every operator space $`I`$ satisfying the ideal conditions of the preceding lemma, if each $`s\in S`$ is fixed by some element of $`I`$, then every finite-dimensional subspace of $`V`$ has a local unit in $`I`$.

**Proof.** By the descending chain condition we may argue by induction on subrepresentations $`C`$. For the zero representation take the empty set. Otherwise the ascending chain condition gives a maximal proper subrepresentation $`B`$ of $`C`$. Adjoin to the finite set for $`B`$ one vector of $`C\setminus B`$. The preceding lemma gives pointwise local units throughout $`C`$. Apply this to $`C=V`$, then use the same lemma to obtain a simultaneous local unit on any finite-dimensional subspace. $`\square`$
