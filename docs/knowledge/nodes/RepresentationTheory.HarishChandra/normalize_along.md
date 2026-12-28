---
id: harish_chandra.normalize_along
title: Normalization by a nonzero composite
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_along
- harish_chandra.regular_specialization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Normalization.NormalizeAlong
  declarations:
  - Langlands.HarishChandra.IsRegularAlong.identity
  - Langlands.HarishChandra.IsRegularAlong.comp
  - Langlands.HarishChandra.IsRegularAlong.smul
  - Langlands.HarishChandra.IsRegularAlong.normalize
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Normalization by a nonzero composite

**Proposition.** Regular specialization along a direction is preserved by taking the identity, composing through an admissible compact module, and multiplying by a scalar. For three generically simple families take regular maps $`F,H`$ out of the first and $`T`$ from the second to the third. Assume $`TF`$ and $`H`$ are nonzero. Then there is exactly one regular map $`B`$ along this direction such that $`BF=H`$.

**Proof.** Intersect the generic sets to specialize the composite. The identity and scalar multiplication are immediate. By proportionality $`H=cTF`$ with $`c\ne0`$. Put $`B=cT`$. Since $`BF\ne0`$, $`B\ne0`$. Every other regular map is a multiple of $`B`$ by proportionality, and the equation with $`F`$ forces the scalar to be one. $`\square`$
