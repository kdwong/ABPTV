---
id: harish_chandra.ordinary_comparison
title: The long image by ordinary exponents
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.comparison_induction
- harish_chandra.ordinary_vanishing
- harish_chandra.proper_maps
- harish_chandra.nonzero_contragredient
- harish_chandra.dual_admissible
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.OrdinaryComparison
  declarations:
  - Langlands.HarishChandra.Parabolic.ordinary_comparison
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The long image by ordinary exponents

**Theorem.** Let $`I`$ and $`O`$ be opposite normalized inductions of an irreducible admissible Levi module with a compact-invariant inducing character trivial on the compact Lie algebra. Suppose the ordinary exponent bound and opposite exponent comparison hold for $`I`$ and $`O^\vee`$, with the respective positive gradings. For any nonzero $`T:I\to O`$, its kernel contains every proper submodule and its image is contained in every nonzero submodule. Every map $`I\to O`$ is a unique scalar multiple of $`T`$.

**Proof.** Vanishing on proper submodules gives the kernel assertion and excludes maps from proper submodules to the simple image. The transpose of $`T`$ is nonzero, and finite duality identifies its source and target with the two inductions of the dual Levi module. With the grading reversed, the scalar of the inducing differential on the dual is unchanged. Apply vanishing to this transpose. The comparison theorem for the two inductions gives the image assertion and scalar uniqueness. $`\square`$
