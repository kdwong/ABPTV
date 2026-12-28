---
id: unitary_shimura.dualizing_standard_modules
title: The Langlands quotient and Weyl products from one Bruhat expansion and duality
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.tempered_monoform
- unitary_shimura.monoform_standard_modules
- harish_chandra.generation_restriction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.DualizingStandardModules
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.dualizing_standard_modules
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The Langlands quotient and Weyl products from one Bruhat expansion and duality

**Theorem.** Let $`E`$ be an irreducible admissible module for the Levi pair, with purely imaginary central exponent on the grading element. Take the opposite parabolics, affine characters, grading line, relative chambers, and induction in stages through adjacent wall Levi subgroups as in the relative chamber theorem. Write $`I=I_P(E,\nu)`$, $`D=I_P(E^\vee,-\nu)`$ and $`O=I_{\bar P}(E,\nu)`$ for normalized induction at the indicated point. Assume the following conditions.

1. The parameter has strictly positive real part off the Levi. The grading and multiplicities give the corresponding real half trace.
2. The ordinary minimal coinvariants of $`E^\vee`$ are nonzero and satisfy the tempered exponent inequalities. The minimal Bruhat expansion holds for $`D`$.
3. The module $`I`$ is finitely generated over $`U(\mathfrak g)`$, and $`D`$ is finitely generated over the enveloping algebra of the minimal nilradical.
4. A dualizing automorphism of the pair transports the opposite parabolic to the initial one, negates the inducing character, and identifies the transported $`E^\vee`$ with $`E`$. Here dualizing means that the twist of the contragredient of every irreducible admissible module is isomorphic to the original module.

Then the compact realizations admit a coherent system of nonzero regular specializations satisfying the exact product law for every length-additive factorization with admissible partial products. The long operator spans $`\mathrm{Hom}(I,O)`$. Its kernel is the greatest proper submodule of $`I`$, and its image is the least nonzero submodule of $`O`$. The image is an irreducible Harish–Chandra module, canonically isomorphic to every simple quotient of $`I`$ relative to the quotient map and the chosen operator.

**Proof.** Evaluation gives finite-dimensional Levi coinvariants. The ordinary tempered inequalities and the Bruhat expansion imply that $`D`$ is monoform by the minimal nilradical argument. Duality and transport identify the simple quotient of $`I`$ with the simple submodule of $`O`$ and give the assertion about the Hom space. Finite generation of $`D`$ over the minimal nilradical implies finite generation over $`\mathfrak g`$. Transfer from the initial chamber now proves finite generation of every required inner induction. The theorem on chamber products with given simple quotient and submodule gives the coherent system. The inversion-set formula converts every admissible length-additive factorization into an increasing sequence of chambers. $`\square`$
