---
id: harish_chandra.gallery_normalization
title: Simultaneous normalization of regular gallery values
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.gallery_intervals
- harish_chandra.normalize_along
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Normalization.GalleryNormalization
  declarations:
  - Langlands.HarishChandra.gallery_normalization
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Simultaneous normalization of regular gallery values

**Theorem.** Suppose all chambers carry generically simple families on the same admissible compact module. Assume each comparable pair admits a gallery value, all complete gallery values are nonzero, and the forms are normalized at a common direction. Then the regular values on all intervals form lines, with representatives $`B_{ji}`$ satisfying $`B_{ii}=1`$ and $`B_{ki}=B_{kj}B_{ji}`$ on increasing triples.

**Proof.** Choose a gallery value $`F_i`$ from the first chamber to each $`i`$. Extending intervals gives nonvanishing of all these maps and all composites $`TF_i`$ with a gallery value from $`i`$ to $`j`$. Normalize uniquely by $`B_{ji}F_i=F_j`$. Proportionality gives the line assertion. The identity and the composite in the formula satisfy the same prescription as the direct map, so uniqueness gives the two equalities. $`\square`$
