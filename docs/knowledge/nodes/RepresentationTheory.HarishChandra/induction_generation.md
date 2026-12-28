---
id: harish_chandra.induction_generation
title: Generation of normalized induction from compact spectral subspaces
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.coinvariant_separation
- harish_chandra.generation_evaluation
- harish_chandra.comparison_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.InductionGeneration
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.generated_induction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Generation of normalized induction from compact spectral subspaces

**Theorem.** Let $`I_P(E,\nu)`$ be normalized induction from an irreducible admissible Levi module with invariant character trivial on the compact Lie algebra. Suppose that the Levi admits the Iwasawa grading of §28 and that its split directions normalize the minimal Levi nilradical. Assume the compact form and adapted directions of §32, with $`X_i-Z_i`$ in the parabolic projecting to the normalizer of the minimal Levi nilradical. If every compact spectral subspace of $`I_P(E^\vee,-\nu)`$ bounded above is finite-dimensional, then $`I_P(E,\nu)`$ is finitely generated over $`U(\mathfrak g)`$.

**Proof.** By the compact pairing, the normalized induction of the contragredient identifies with the contragredient of the given induction. Its evaluation followed by passage to minimal Levi coinvariants separates vectors by compact translates and has finite-dimensional target. Its kernel is preserved by the differences $`X_i-Z_i`$. The generation theorem for finite evaluation applies. $`\square`$
