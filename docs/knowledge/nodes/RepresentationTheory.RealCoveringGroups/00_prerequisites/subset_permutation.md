---
id: unitary_shimura.subset_permutation
title: Permutations of subsets of fixed cardinality
kind: definition
status: formalized
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SubsetPermutation
  declarations:
  - Langlands.RealCoveringGroups.subsetPermutation
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
---

# Permutations of subsets of fixed cardinality

**Definition.** Let $`I`$ be a set and let $`k`$ be a nonnegative integer. Write
$`\mathcal P_k(I)`$ for the set of finite subsets of $`I`$ of cardinality $`k`$.
For a permutation $`s`$ of $`I`$, its induced permutation of $`\mathcal P_k(I)`$
sends $`A`$ to $`s(A)`$. Its inverse is induced by $`s^{-1}`$.
