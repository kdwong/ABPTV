---
id: harish_chandra.ordinary_reflection
title: A simple reflection of an ordinary affine weight
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.minimal_wall
- harish_chandra.ordinary_type
- harish_chandra.linear_weights
- harish_chandra.split_extension
- harish_chandra.minimal_frobenius
- harish_chandra.reflected_form
- harish_chandra.transverse_parameters
- harish_chandra.generic_wall
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.OrdinaryReflection
  declarations:
  - Langlands.HarishChandra.Parabolic.MinimalWall.reflect
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A simple reflection of an ordinary affine weight

**Theorem.** Let $`(\rho,\sigma_z)`$ be a family of algebraic $`(\mathfrak g,K)`$-modules with common countably spanned compact representation. Fix a minimal wall $`(i,Z,r,s)`$. If the ordinary weight $`c+zb`$ occurs for uncountably many $`z`$ and $`b\circ s\ne b`$, then

$$
 y\longmapsto c(sy)-r(sy)+r(y)+zb(sy)
$$

is an ordinary weight for uncountably many $`z`$.

**Proof.** Extend $`c,b`$ to linear forms and realize the affine line $`c+zb-r`$ by the inducing characters of the minimal wall. Choose a single compact type $`T`$ and nonzero maps from the given modules to $`T`$ carrying the ordinary equations for uncountably many parameters. Extend $`T`$ trivially across the split summand. Minimal parabolic reciprocity gives nonzero maps to the first principal series. The line is transverse to the wall. Away from a countable exceptional set, the two minimal inductions are isomorphic by induction in stages and the generic equivalence in the wall Levi subgroup. Composing with this isomorphism preserves nonvanishing. Evaluation after the compact representative gives the displayed weight, with the source half trace subtracted at $`sy`$ and the target half trace added there. $`\square`$
