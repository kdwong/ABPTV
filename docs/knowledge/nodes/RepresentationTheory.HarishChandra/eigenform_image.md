---
id: harish_chandra.eigenform_image
title: Detection of the simple image by one ordinary weight
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_comparison
- harish_chandra.jacquet_pullback
- harish_chandra.simple_image
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.EigenformImage
  declarations:
  - Langlands.HarishChandra.Jacquet.eigenform_image
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Detection of the simple image by one ordinary weight

**Proposition.** Suppose $`T:V\to W`$ has greatest proper kernel and every morphism from $`V`$ to $`W`$ is a unique scalar multiple of $`T`$. Fix a nonzero space of ordinary eigenforms of $`W`$. If pullback by a morphism $`U:V\to W`$ is injective on that space, then $`U\ne0`$, $`\ker U`$ is greatest proper, $`\mathrm{im}U`$ is irreducible, and every morphism $`V\to W`$ is a unique scalar multiple of $`U`$.

**Proof.** The [[node:harish_chandra.jacquet_pullback|pullback criterion]] yields $`U\ne0`$. Write $`U=cT`$. Then $`c\ne0`$, so $`\ker U=\ker T`$ and $`\mathrm{im}U`$ is simple by [[node:harish_chandra.simple_image|the greatest kernel proposition]]. Multiplication by $`c`$ is a bijection of the scalar field. This gives the last assertion. $`\square`$
