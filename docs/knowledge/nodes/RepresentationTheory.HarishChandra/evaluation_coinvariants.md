---
id: harish_chandra.evaluation_coinvariants
title: Evaluation on minimal coinvariants and preservation of the kernel
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.minimal_evaluation
- harish_chandra.jacquet_evaluation
- harish_chandra.finite_coinvariants
- harish_chandra.jacquet_power
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.EvaluationCoinvariants
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.evaluation_inclusion
  - Langlands.HarishChandra.Parabolic.Splitting.finite_inducing_coinvariants
  - Langlands.HarishChandra.Parabolic.Splitting.stable_evaluation_kernel
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Evaluation on minimal coinvariants and preservation of the kernel

**Proposition.** Write $`I=I_P(E,\nu)`$ and let $`q:I\to E`$ be evaluation. Let $`\mathfrak u`$ be a Lie algebra whose image in $`\mathfrak g`$ is spanned by the positive radical directions and the images of a set $`M`$ of nonzero Levi root directions. Then $`q(\mathfrak u I)\subseteq M E`$, and the evaluation kernel is stable under the Levi. If $`I`$ is finitely generated over $`U(\mathfrak u)`$, then $`E/ME`$ is finite dimensional.

**Proof.** Evaluation kills the radical action. A nonzero Levi root vector is a scalar multiple of a bracket, so the character and half trace terms vanish on it. The Levi action under evaluation downstairs sends the kernel of evaluation to zero. Hence evaluation induces a surjection $`I/\mathfrak u I\to E/ME`$. The images of finitely many generators span the first quotient, proving finite dimensionality of the second. $`\square`$
