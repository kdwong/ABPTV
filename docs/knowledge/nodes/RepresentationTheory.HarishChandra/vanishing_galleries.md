---
id: harish_chandra.vanishing_galleries
title: Gallery products from vanishing on proper submodules
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.head_galleries
- harish_chandra.vanishing_comparison
- harish_chandra.opposite_induction
- harish_chandra.standard_galleries
- harish_chandra.transfer_line
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.VanishingGalleries
  declarations:
  - Langlands.HarishChandra.Parabolic.vanishing_galleries
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Gallery products from vanishing on proper submodules

**Theorem.** In the gallery theorem assume the initial induction at the given parameter is finitely generated. In place of a given long map with greatest proper kernel, least nonzero image and scalar uniqueness assume the two vanishing assertions of the preceding comparison proposition. Then the gallery operators exist, with all product identities. The long operator has those three properties, its image is simple, and it identifies this image with each simple quotient of the source.

**Proof.** The grading line and finite generation give a nonzero morphism between the two opposite inductions. By comparison it has the three required properties, which are preserved by the compact realization equivalences. Apply the gallery theorem and transfer the properties to its nonzero long value. Admissibility of the source follows from compact restriction. The greatest proper kernel gives finite generation and identifies the image with every simple quotient by the quotient theorem. $`\square`$
