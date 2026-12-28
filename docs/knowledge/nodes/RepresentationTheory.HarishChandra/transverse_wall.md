---
id: harish_chandra.transverse_wall
title: A generic line in one wall
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.wall_product
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.TransverseWall
  declarations:
  - Langlands.HarishChandra.transverse_wall
  - Langlands.HarishChandra.IsWallProduct.transverse
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A generic line in one wall

**Proposition.** For distinct linear forms $`\ell_j`$ with $`\ell_j(w)=1`$, fix an index $`i`$ of the product. There exists $`y\in\ker\ell_i`$ with $`\ell_j(y)\ne0`$ for all $`j\ne i`$. For every such direction, the product at $`x+ty`$ is nonzero off a countable set.

**Proof.** Choose $`z`$ outside the finitely many proper hyperplanes $`(\ell_j-\ell_i)(z)=0`$, and put $`y=z-\ell_i(z)w`$. The $`i`$th factor is the nonzero constant value at the distinguished point. All the other factors are bijective off a countable set since their arguments are nonconstant affine functions of $`t`$. Precomposition with a surjection and postcomposition with an injection preserve a nonzero map. $`\square`$
