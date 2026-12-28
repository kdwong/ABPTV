---
id: harish_chandra.gallery_nonzero
title: Nonvanishing for the simultaneous actions
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.gallery_value
- harish_chandra.wall_nonzero
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Normalization.GalleryNonzero
  declarations:
  - Langlands.HarishChandra.IsGalleryValue.nonzero
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Nonvanishing for the simultaneous actions

**Corollary.** For two polynomial families on a common admissible countably spanned compact module, suppose the morphism space at $`x`$ is spanned by a map with greatest proper kernel and least nonzero image. Each gallery value with distinct normalized coordinates is nonzero.

**Proof.** The compact maps in the family intertwine both actions on the generic set and therefore intertwine every word in these actions. Apply the preceding theorem to the simultaneous representations. $`\square`$
