---
id: unitary_shimura.algebraic_standard_modules
title: Standard operators from the algebraic generation theorem and a Bruhat expansion
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.algebraic_generation
- harish_chandra.iwasawa_grading
- unitary_shimura.dualizing_standard_modules
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.AlgebraicStandardModules
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.algebraic_standard_modules
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Standard operators from the algebraic generation theorem and a Bruhat expansion

**Theorem.** Let $`E`$ be any irreducible admissible inducing module and assume the strict chamber, tempered exponent, dualizing and adjacent parabolic hypotheses of the dualizing standard module theorem. Let $`D=I_P(E^\vee,-\nu)`$. Assume a minimal Bruhat expansion of the torsion in $`D^*`$. Assume the indicated minimal radicals have Iwasawa gradings for the two pairs. On the Levi side assume that the split subspace normalizes the minimal radical. Impose the compact form, integral span and adapted direction hypotheses of the algebraic generation theorem on the ambient pair and the initial parabolic.

Then $`I_P(E,\nu)`$ is a Harish–Chandra module. There is a coherent rational system of standard operators regular and nonzero on increasing intervals at the given parameter. All admissible length-additive Weyl factorizations give exact products. The operator from the initial to the opposite chamber spans the space of homomorphisms, has greatest proper kernel and least nonzero image. Its image is an irreducible Harish–Chandra module, canonically isomorphic to every irreducible quotient by the unique map compatible with the two quotient projections.

**Proof.** The algebraic generation theorem applies to $`D`$ and $`I_P(E,\nu)`$. The ambient Iwasawa grading gives finite generation of $`D`$ over the enveloping algebra of the minimal nilradical. The minimal Levi quotient of $`E^\vee`$ is nonzero by the nonvanishing theorem for the Levi grading. The remaining assertions follow from the dualizing standard module theorem. $`\square`$
