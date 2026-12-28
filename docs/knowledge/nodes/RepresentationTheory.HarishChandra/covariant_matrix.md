---
id: harish_chandra.covariant_matrix
title: Covariance of a matrix of Lie elements
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.osborne_compact
- harish_chandra.infinitesimal_trace
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.CovariantMatrix
  declarations:
  - Langlands.HarishChandra.Osborne.IsCovariant
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Covariance of a matrix of Lie elements

**Definition.** A finite square matrix $`A`$ with entries in $`\mathfrak g`$ is *covariant* for a Harish-Chandra pair if the following two properties hold.

1. For every $`k\in K`$ there is an invertible complex matrix $`U`$ such that $`\mathrm{Ad}(k)A=UAU^{-1}`$.
2. For every $`X\in\mathfrak g`$ there is a complex matrix $`B`$ such that $`[X,A]=AB-BA`$.

The group and Lie algebra act entry by entry on the left. Products with complex matrices on the right use scalar multiplication of Lie elements.
