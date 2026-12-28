---
id: harish_chandra.algebraic_generation
title: Algebraic finite generation for arbitrary twists of normalized induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.induction_generation
- harish_chandra.finite_sublevel
- harish_chandra.coinvariant_separation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.AlgebraicGeneration
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.harish_chandra_induction
  - Langlands.HarishChandra.Parabolic.Splitting.algebraic_generation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Algebraic finite generation for arbitrary twists of normalized induction

**Theorem.** Let $`E`$ be an irreducible admissible algebraic Levi module and $`\nu`$ an invariant Lie character trivial on the compact Lie algebra. Suppose the Levi has an Iwasawa grading whose split subspace normalizes its minimal nilradical. Assume the ambient group has a compact family with integral span, adapted noncompact directions, and differences $`X_i-Z_i`$ in the parabolic mapping into the normalizer of that nilradical. The normalized induction $`I_P(E,\nu)`$ and $`I_P(E^\vee,-\nu)`$ are Harish–Chandra modules.

**Proof.** Admissibility follows from compact induction. For the contragredient datum the composite of evaluation with the minimal Levi quotient has finite target and separates by compact translates. The theorem on integral compact directions gives finite-dimensional bounded compact spectral subspaces. Apply the generation theorem for normalized induction, then repeat with the contragredient datum. No inequality on the parameter or exponents of the inducing module occurs. $`\square`$
