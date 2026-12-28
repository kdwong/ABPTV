---
id: harish_chandra.generic_wall
title: Generic equivalence across a relative wall
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.wall_stage
- harish_chandra.outer_equivalence
- harish_chandra.generic_opposite
- harish_chandra.countable_induction
- harish_chandra.wall_product
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericWall
  declarations:
  - Langlands.HarishChandra.Parabolic.WallStage.generic
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Generic equivalence across a relative wall

**Theorem.** For an irreducible admissible Levi module in two compact induction families related by a wall stage with normalized parameter $`L(w)=1`$, the two joint representations are isomorphic except at a countable set of parameters on each affine line parallel to $`w`$. No condition on finite generation at the chosen parameter is required.

**Proof.** Realize the two inner inductions by compact sections. Their underlying compact module is countably spanned by the countability result for admissible induction from a simple module. The generic opposite theorem gives a nonzero morphism off a countable set. By generic simplicity of its source it is injective after excluding a further countable set. Induction in stages and the outer equivalence lemma give the isomorphism. The pullback of the exceptional set has countable intersection with each of the given lines because $`L(w)=1`$. $`\square`$
