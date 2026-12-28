---
id: unitary_shimura.finite_standard_modules
title: The standard operators from a countable localized filtration
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.localized_standard_modules
- unitary_shimura.countable_generation
- harish_chandra.simple_dual_coinvariants
- harish_chandra.induction_bounds
- harish_chandra.dual_simplicity
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.FiniteStandardModules
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.finite_standard_modules
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The standard operators from a countable localized filtration

**Theorem.** Consider normalized induction $`I=I_P(E,\nu)`$ with irreducible admissible Levi module $`E`$. Write $`D=I_P(E^\vee,-\nu)`$. Assume the chamber, opposite parabolic, dualizing automorphism, and tempered exponent hypotheses of [[node:unitary_shimura.localized_standard_modules|the localized standard module theorem]]. Require infinitesimal Iwasawa decompositions for the ambient and Levi pairs with the indicated minimal nilradicals. Assume a regular refinement of the ambient grading. Suppose that the full minimal torsion dual of $`D`$ admits the countable localized cell filtration.

Then $`I`$ is a Harish-Chandra module. There is a rational choice of standard operators, regular and nonzero on increasing intervals at this parameter, such that every admissible length-additive Weyl factorization gives the same product. Its long operator $`T`$ spans $`\mathrm{Hom}_{(\mathfrak g,K)}(I,I_{\bar P}(E,\nu))`$. Its kernel is the greatest proper submodule of $`I`$. Its image is irreducible, is the least nonzero submodule of the opposite induction, and is canonically isomorphic to every irreducible quotient of $`I`$ by the isomorphism intertwining the quotient maps.

**Proof.** The minimal ordinary quotient of $`E^\vee`$ is finite dimensional by the simple contragredient proposition for the Levi. The restricted dual $`E^\vee`$ is irreducible admissible. Apply the uniform bound theorem for normalized induction along the grading line through $`-\nu`$. This bounds the ordinary exponents on every submodule of $`D`$. Apply the generation theorem for the pair $`I,D`$ to the countable localized filtration and ordinary bounds. Forgetting countability gives an ordinary localized filtration. The ambient Iwasawa decomposition supplies the remaining hypotheses of the localized standard module theorem. $`\square`$
