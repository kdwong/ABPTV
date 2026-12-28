---
id: harish_chandra.monoform_induction
title: A criterion for monoformness of a parabolic induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_estimate
- harish_chandra.jacquet_graph_zero
- harish_chandra.monoform
- harish_chandra.evaluation_submodule
- harish_chandra.normalized_induction
- harish_chandra.jacquet_evaluation
- harish_chandra.jacquet_roots
- harish_chandra.jacquet_positive
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.MonoformInduction
  declarations:
  - Langlands.HarishChandra.Parabolic.monoform_induction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A criterion for monoformness of a parabolic induction

**Theorem.** Let $`P`$ be a parabolic splitting with Levi $`L`$,
$`E`$ an irreducible Levi module, and $`\nu`$ an invariant character
vanishing on the compact Lie algebra. Write
$`D=I_P(E,\nu)`$, $`q:D\to E`$ for evaluation, and $`a`$ for a Levi
element acting by $`\omega`$ on $`E`$. Use the positive homogeneous
directions of $`\ker(\mathfrak p\to\mathfrak l)`$ for the action
of $`a`$. Suppose the following hypotheses hold.

* A finite-dimensional nilpotent Lie algebra $`\mathfrak u`$ maps
  into $`\mathfrak p`$, its image contains these directions, and $`D`$
  is finitely generated over $`U(\mathfrak u)`$.
* The space of $`\mathfrak u`$-coinvariants of the twisted inducing
  module is nonzero.
* The ordinary exponent condition of
  [[node:harish_chandra.jacquet_estimate|the first quotient]] holds
  for these directions acting on $`D`$, with distinguished weight
  $`\chi=\nu(a)+\rho_P(a)+\omega`$ and subspace $`\ker q`$.

Then $`D`$ is [[node:harish_chandra.monoform|monoform]].

**Proof.** The twist and inflation of $`E`$ are irreducible, so
[[node:harish_chandra.evaluation_submodule|evaluation on any nonzero
submodule]] is surjective. Evaluation is surjective on the full
induction by the extension theorem, and the coinvariant hypothesis
gives $`q(\mathfrak uD)\ne E`$. The scalar on evaluation is $`\chi`$
by normalized induction. The positive weights belong to a finite
set by the adjoint representation. Apply
[[node:harish_chandra.jacquet_graph_zero|the extremal graph theorem]]
and the graph criterion. $`\square`$

For the dual induction in the Langlands problem the substitutions
are $`E^\vee,-\nu,-\omega`$, and $`\mathfrak u`$ may be the nilradical
of a compatible minimal parabolic.
