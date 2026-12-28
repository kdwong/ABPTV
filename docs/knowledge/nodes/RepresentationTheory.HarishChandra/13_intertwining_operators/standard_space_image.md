---
id: unitary_shimura.standard_space_image
title: The long image and all regular increasing products
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.standard_space
- harish_chandra.compact_comparison
- unitary_shimura.standard_line_image
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.StandardSpaceImage
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.standard_space_image
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The long image and all regular increasing products

In the setting of the general factorization theorem assume
nonzero ordinary inducing coinvariants and the ordinary
exponent estimates and leading pairings of the Jacquet
comparison theorem at the two ends. The regular increasing
products from the initial to the opposite chamber all equal
one operator. Its image is the simple socle of the target
and is the unique irreducible quotient of the source, with
the identification unique over the quotient maps. Its kernel
contains all proper submodules of the source. This operator
spans the entire morphism space at the two ends.

**Proof.** Evaluation yields a nonzero ordinary eigenform in
the opposite chamber. Apply the factorization theorem in
several variables. Its long operator is nonzero by the
conclusion for the full interval. Apply compact comparison
at the endpoints. $`\square`$
