---
id: unitary_shimura.cartan_monoform
title: Monoformness from the ordinary Levi exponent criterion
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_leading
- unitary_shimura.tempered_relative
- harish_chandra.affine_monoform
- harish_chandra.grading_character
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanMonoform
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.cartan_monoform
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Monoformness from the ordinary Levi exponent criterion

**Theorem.** Assume the minimal wall, Cartan refinement, grading, root space and Iwasawa hypotheses of the strict relative exponent theorem. Let $`E`$ be an irreducible admissible inducing module satisfying the ordinary tempered criterion with nonzero minimal coinvariants, and let $`\nu`$ have the indicated negative real parameter. Assume that every induction by a character invariant under the compact Levi and trivial on its Lie algebra is finitely generated over the enveloping algebra of the minimal radical. Then $`I_P(E,\nu)`$ is monoform. Thus every nonzero morphism from a submodule into this induction is injective.

**Proof.** Construct the affine family $`\nu_z=\nu+z\kappa(a,-)`$ and realize it on the space of regular compact sections. Transport finite generation through the equivalence of realizations. The strict relative exponent theorem yields a countable list of affine exponents, none of whose constant terms meets the ray $`\chi-\mathbb R_{\ge0}`$. The monoformness theorem for affine families now applies. $`\square`$
