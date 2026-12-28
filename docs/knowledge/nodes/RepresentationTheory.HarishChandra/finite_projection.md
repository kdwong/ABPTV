---
id: harish_chandra.finite_projection
title: Central projections onto finite sums of compact types
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.isotypic
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteProjection
  declarations:
  - Langlands.HarishChandra.finite_projection
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Central projections onto finite sums of compact types

**Theorem.** Let $`K`$ be reductive and let $`V`$ be a rational
$`K`$-module of finite multiplicities. For any $`v,w\in V`$ there are a
finite dimensional $`K`$-submodule $`U\subseteq V`$ containing $`v,w`$ and
a $`K`$-equivariant retraction $`p\colon V\to U`$ such that for inclusion
$`j\colon U\to V`$ and every $`T\in\mathrm{End}_K(V)`$,

$$
              Tjp=jpT.
$$

**Proof.** Use the internal direct sum of the
[[node:harish_chandra.isotypic|isotypic components]]. A finite
collection of components contains the supports of both vectors.
Each component has finite dimension. Project onto the sum of the
chosen components along the sum of the others. Every endomorphism
preserves each isotypic component, so commutes with this projection.
$`\square`$
