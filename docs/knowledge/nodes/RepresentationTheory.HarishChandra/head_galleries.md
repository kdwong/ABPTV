---
id: harish_chandra.head_galleries
title: Standard gallery products from a simple quotient and simple submodule
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.standard_galleries
- harish_chandra.transfer_line
- harish_chandra.standard_finiteness
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.HeadGalleries
  declarations:
  - Langlands.HarishChandra.Parabolic.head_galleries
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Standard gallery products from a simple quotient and simple submodule

**Theorem.** Assume the algebraic induction, direction, affine character and stage hypotheses of the standard gallery theorem. If a nonzero morphism between the two canonical endpoint inductions spans the whole space of morphisms and has greatest proper kernel and least nonzero image, the normalized gallery system has the same properties at the two endpoints. The long image is irreducible, is a Harish-Chandra module, and is uniquely isomorphic to each simple quotient compatibly with the projection. The source is a Harish-Chandra module.

**Proof.** Transfer the three properties to the two compact realizations using the evaluation isomorphisms. The standard gallery theorem provides a system with nonzero long value. The long value has the same properties by proportionality. The least nonzero image is simple. The greatest kernel implies finite generation, and admissibility follows by evaluation. Any simple quotient has the same kernel, hence induces the unique compatible isomorphism. $`\square`$
