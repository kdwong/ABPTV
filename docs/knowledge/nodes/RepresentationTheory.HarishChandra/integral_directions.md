---
id: harish_chandra.integral_directions
title: Integral compact directions
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_form
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.IntegralDirections
  declarations:
  - Langlands.HarishChandra.Casimir.IsIntegralDirection
  - Langlands.HarishChandra.Casimir.HasIntegralSpan
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Integral compact directions

**Definition.** A direction $`Y\in\mathfrak k`$ is *integral* if, for each $`s\in\mathbb R`$ and each nonzero $`a\in\mathcal O(K)`$, the relation $`Ya=\sqrt{-1}s a`$ implies $`s\in\mathbb Z`$. Here $`Y`$ acts by the left-invariant derivation. A finite family $`z_i`$ has *integral span* if there is a finite set of integral directions in its real span which spans $`\mathfrak k`$ over $`\mathbb C`$.
