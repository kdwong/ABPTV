---
id: harish_chandra.wall_induction
title: An adjacent operator from parabolic and character factorizations
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.wall_stage
- harish_chandra.parabolic_stage
- harish_chandra.induced_wall_family
- harish_chandra.grading_line
- harish_chandra.is_compact_family
- harish_chandra.finite_generation_equiv
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.WallInduction
  declarations:
  - Langlands.HarishChandra.Parabolic.WallInduction
  - Langlands.HarishChandra.Parabolic.WallInduction.gallery
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# An adjacent operator from parabolic and character factorizations

**Definition.** The two parabolics are obtained as inverse images of opposite parabolics in one larger Levi. The common outer character and the inner character on a grading line add to the direct character. The latter inner parameter is the specified normalized wall coordinate. Require the usual compact invariance and vanishing of the characters and finite generation of the inner source at the given point.

**Proposition.** For irreducible admissible original inducing module, these conditions imply existence of a gallery value for the single wall, in any common compact realization.

**Proof.** Construct both inner realizations on regular compact sections. The inverse image condition supplies the outer evaluations on the given direct representations by induction in stages. Transport finite generation of the inner source to its compact realization. The opposite line theorem gives the inner specialization and generic simplicity on that line. Apply the one-coordinate induction theorem. $`\square`$
