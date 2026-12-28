---
id: harish_chandra.compact_directions
title: Compact tangent directions and short paths
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_operator
- harish_chandra.compact_real_restriction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactDirections
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactDirections
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Compact tangent directions and short paths

**Definition.** Let $`r:\mathcal A\to C(L,\mathbb C)`$ be a unital homomorphism, $`e\in L`$, and let $`(D_j)`$ be finitely many derivations. Require that at every point $`k`$, $`r(D_j f)(k)`$ is the derivative along a single real curve through $`k`$ for all $`f`$. In addition require that, for each neighborhood $`U`$ of $`e`$ and each $`\delta>0`$, all points sufficiently near $`e`$ are joined to $`e`$ inside $`U`$ by paths on $`[0,1]`$ with velocity $`\sum_j w_j(t)D_j`$ on restricted functions and $`\sum_j|w_j(t)|\le\delta`$. This is the compact direction condition.
