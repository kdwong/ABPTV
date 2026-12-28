---
id: harish_chandra.generation_evaluation
title: Finite generation from a parabolic evaluation on the contragredient
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_detection
- harish_chandra.finite_evaluation_forms
- harish_chandra.generating_dual
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.GenerationEvaluation
  declarations:
  - Langlands.HarishChandra.Casimir.IsCompactForm.generated_evaluation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite generation from a parabolic evaluation on the contragredient

**Theorem.** Let $`V,D`$ be algebraic pair modules with an isomorphism $`D\simeq V^\vee`$. Assume the compact form conditions, adapted directions and finite-dimensional compact spectral sublevels for $`D`$. Suppose $`q:D\to E_0`$ is a complex linear map with $`E_0`$ finite dimensional, such that the compact translates of $`q`$ separate points and $`\ker q`$ is preserved by all $`X_i-Z_i`$. Then $`V`$ is finitely generated over $`U(\mathfrak g)`$.

**Proof.** The real kernel of $`q`$ has finite codimension. Take the real forms of the finite evaluation proposition for the given differences of the Lie actions. Their compact translates separate points because their common kernel is $`\ker q`$. The compact detection theorem gives a finite-dimensional subspace of $`D`$ meeting every nonzero submodule nontrivially. Now apply the dual criterion for generation. $`\square`$
