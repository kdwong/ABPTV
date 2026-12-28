---
id: harish_chandra.product_inverse
title: Denominators of the inverse of a wall product
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.wall_inverse
- harish_chandra.wall_product
- harish_chandra.multiple_operators
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.ProductInverse
  declarations:
  - Langlands.HarishChandra.HasMultiple.restrict
  - Langlands.HarishChandra.IsWallProduct.inverse
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Denominators of the inverse of a wall product

**Proposition.** Let $`p`$ be a polynomial nonzero somewhere on every affine wall of a product. The product has a generic left inverse whose coefficients are in $`M(1)`$ relative to $`p`$.

**Proof.** For a single factor use the inverse in one coordinate. Take the identity for the empty product. For a composite, intersect the generic sets and compose the two left inverses in the reverse order. Membership in $`M(1)`$ persists under restriction of the set and follows for the composite by the finite-dimensional expansion of coefficients. $`\square`$
