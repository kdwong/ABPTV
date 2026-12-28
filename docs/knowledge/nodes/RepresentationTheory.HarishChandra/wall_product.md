---
id: harish_chandra.wall_product
title: Products in distinct wall coordinates
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.operator_value
- harish_chandra.generic_along
- harish_chandra.line_pullback
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WallProduct
  declarations:
  - Langlands.HarishChandra.IsWallProduct
  - Langlands.HarishChandra.generic_coordinate
  - Langlands.HarishChandra.radial_coordinate
  - Langlands.HarishChandra.IsWallProduct.regular
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Products in distinct wall coordinates

**Definition.** Fix a compact representation, normalized linear forms $`\ell_i`$ and a point $`x`$. Form families by taking the identity, the families $`A_i(\ell_i(z))`$ regular with nonzero value at $`\ell_i(x)`$ and invertible off a countable set, and products of families using disjoint sets of indices. Keep the set of indices with each family.

**Lemma.** Every such product has regular coefficients on a parameter set $`U`$ generic in the direction $`w`$ with $`\ell_i(w)=1`$. Every line through $`x`$ meets the complement of $`U`$ in at most countably many parameter values, including when it lies in a wall.

**Proof.** Include $`\ell_i(x)`$ in the set of allowed values of each factor. A coordinate on a line through $`x`$ is either constant with this value or injective. The pullback of a one-variable polynomial is polynomial. Intersect the finitely many sets and specialize the composition using admissibility. $`\square`$
