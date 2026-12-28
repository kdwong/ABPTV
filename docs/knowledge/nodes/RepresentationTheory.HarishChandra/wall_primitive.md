---
id: harish_chandra.wall_primitive
title: There is no common vanishing factor in a product over distinct walls
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.transverse_wall
- harish_chandra.factor_restriction
- harish_chandra.product_inverse
- harish_chandra.multiple_operators
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WallPrimitive
  declarations:
  - Langlands.HarishChandra.IsWallProduct.primitive
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# There is no common vanishing factor in a product over distinct walls

**Theorem.** Let the compact representation be nonzero, admissible and countably spanned. Let $`A`$ be a product over distinct wall forms $`\ell_i`$ normalized by $`\ell_i(w)=1`$. If $`p`$ is a polynomial common local factor of the coefficients on a parameter set generic along $`w`$, then $`p(x)\ne0`$.

**Proof.** If $`p`$ vanishes identically on one of the walls, restrict to a line through $`x`$ in that wall, transverse to all others. The factor restriction theorem forces the product to vanish away from a countable set. The transverse wall theorem implies the opposite on a co-countable set, which is impossible over $`\mathbb C`$. Thus the denominators of the generic inverse may all be cancelled modulo $`p`$. On the intersection of the generic sets the product with that inverse equals the identity. Apply the cancellation theorem to a nonzero coefficient of the identity. $`\square`$
