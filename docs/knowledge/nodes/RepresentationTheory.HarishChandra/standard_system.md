---
id: harish_chandra.standard_system
title: Normalized standard operators on a compact realization
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.along_cocycle
- harish_chandra.regular_along
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardSystem
  declarations:
  - Langlands.HarishChandra.IsStandardSystem
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Normalized standard operators on a compact realization

**Definition.** Let $`\rho`$ be the common compact action, $`\pi_i(z)`$ the infinitesimal actions, and $`C_i`$ the finite sets of walls separating the chambers from a fixed initial chamber. Write $`i\le j`$ for $`C_i\subseteq C_j`$. Fix a point $`x`$ and a direction $`w`$ in the space of characters.

A normalized system consists of maps $`D_{ji}`$ at $`x`$ which for every $`i\le j`$ are nonzero regular specializations in direction $`w`$ and span the entire space of such specializations. Moreover $`D_{ii}=1`$, and $`D_{ki}=D_{kj}D_{ji}`$ for every $`i\le j\le k`$. One rational cocycle on a Zariski dense set must specialize regularly at $`x`$ to all these maps for $`i\le j`$. No regularity of the inverse is required at $`x`$.
