---
id: harish_chandra.vanishing_comparison
title: The long line by vanishing on the two sides
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.proper_maps
- harish_chandra.comparison_induction
- harish_chandra.nonzero_contragredient
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.VanishingComparison
  declarations:
  - Langlands.HarishChandra.Parabolic.vanishing_comparison
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The long line by vanishing on the two sides

**Proposition.** Let $`I,O`$ be the two normalized inductions from $`E,\nu`$ for two splittings of the same Levi pair, with admissible inducing module. Assume $`\mathrm{Hom}(C,O)=0`$ for each proper submodule $`C\subset I`$ and $`\mathrm{Hom}(C',I^\vee)=0`$ for each proper submodule $`C'\subset O^\vee`$. Then every nonzero morphism $`T:I\to O`$ has the greatest proper kernel and least nonzero image, and spans $`\mathrm{Hom}(I,O)`$.

**Proof.** The first hypothesis gives the greatest proper kernel and rules out nonzero maps from a proper submodule to the image. Take the finite transpose of $`T`$ and use algebraic contragredience for induction. This map is nonzero and the second hypothesis gives its greatest proper kernel. The comparison theorem for the two inductions gives the least image and scalar uniqueness. $`\square`$
