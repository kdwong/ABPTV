---
id: harish_chandra.gallery_value
title: Specialization along a gallery
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.wall_product
- harish_chandra.regular_along
- harish_chandra.pair_category
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Normalization.GalleryValue
  declarations:
  - Langlands.HarishChandra.IsGalleryValue
  - Langlands.HarishChandra.IsGalleryValue.identity
  - Langlands.HarishChandra.IsGalleryValue.comp
  - Langlands.HarishChandra.IsGalleryValue.regular
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Specialization along a gallery

**Definition.** Let $`\sigma,\delta`$ be families of infinitesimal actions on a common compact module. A simultaneous map $`T`$ at $`x`$ is a gallery value with wall set $`I`$ if $`T=A(x)`$ for a product over $`I`$ which intertwines the infinitesimal actions on a set generic along $`w`$.

**Proposition.** The identity is a gallery value for the empty set, and gallery values over disjoint sets compose. Under admissibility and $`\ell_i(w)=1`$, each gallery value is a regular specialization.

**Proof.** Composition uses the intersection of the two generic sets. For regularity intersect the set of intertwining equations with the generic set defining the regular value of the product. $`\square`$
