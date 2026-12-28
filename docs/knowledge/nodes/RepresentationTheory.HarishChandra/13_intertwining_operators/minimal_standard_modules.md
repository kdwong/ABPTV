---
id: unitary_shimura.minimal_standard_modules
title: The Langlands quotient and Weyl products from minimal Jacquet modules
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.tempered_leading
- harish_chandra.leading_vanishing
- harish_chandra.minimal_generation
- harish_chandra.wall_generation
- harish_chandra.bidual_leading
- harish_chandra.vanishing_galleries
- unitary_shimura.weyl_products
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.MinimalStandardModules
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.minimal_standard_modules
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The Langlands quotient and Weyl products from minimal Jacquet modules

**Theorem.** Take an irreducible admissible Levi module $`E`$ and an affine family of compatible twists in the setting of the relative chamber theorem, with strictly positive real parameter outside the Levi. Assume the opposite splittings, initial grading line, compatible wall forms, either finite generation of the initial induction or a reverse pairing on it, and induction in stages through each wall Levi. For the stage condition one may assume the geometric factorizations together with finite generation of the canonical induction from the contragredient data, or the individual wall factorizations with finite generation at each wall. Match the grading, real parameter and half trace as in the tempered estimate. Assume the ordinary minimal tempered criterion and nonzero finite minimal coinvariants on $`E^\vee,E`$ for the two choices of positive system, and the two minimal Bruhat expansions on $`I_P(E^\vee,-\nu), I_{\bar P}(E,\nu)`$. Assume the minimal pairings on submodules of $`I_P(E,\nu), I_{\bar P}(E^\vee,-\nu)`$.

Then the compact sections admit a system of regular nonzero standard operators satisfying every admissible length-additive Weyl product formula. Its long value spans the entire morphism space between the ends, has greatest proper kernel, and has the unique simple quotient as its image. This image is the least nonzero submodule at the opposite end, and both the source and image are Harish-Chandra modules.

**Proof.** Finite generation from the contragredient data and the geometric stage identities imply the individual wall conditions by the theorem on generation in all chambers. The minimal tempered estimate applies to the two negative inductions by the opposite trace identity. Transfer the second conclusion to the bidual. In the alternative with a reverse pairing, the minimal generation theorem gives finite generation of the initial module. The minimal pairings give both comparisons at the possibly singular grading. A minimal Levi root vector is a bracket up to scalar by evaluating its root at the corresponding coroot. Thus evaluation on the nonzero minimal Levi quotient supplies the required ordinary eigenform on each side. The vanishing theorem applies twice. Use the theorem on gallery products from vanishing and the identification of the chambers with admissible Weyl elements. The length criterion gives the product formula. $`\square`$
