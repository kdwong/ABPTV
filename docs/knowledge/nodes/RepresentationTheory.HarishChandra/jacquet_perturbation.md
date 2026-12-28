---
id: harish_chandra.jacquet_perturbation
title: Independence of the locally finite Jacquet space
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.positive_kernel
- harish_chandra.commuting_finite
- harish_chandra.completed_actions
- harish_chandra.positive_perturbation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPerturbation
  declarations:
  - Langlands.HarishChandra.Jacquet.PositivePerturbation.wallAction
  - Langlands.HarishChandra.Jacquet.finiteJacquet_eq
  - Langlands.HarishChandra.Jacquet.PositivePerturbation.finite_eq
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Independence of the locally finite Jacquet space

**Theorem.** Suppose the first nilradical quotient is finite dimensional. Any two commuting positive gradings have the same locally finite part on the completion. In particular for a positive perturbation of $`a`$ by $`b`$, the spaces for $`a+tb`$, $`t>0`$, coincide with that for $`b`$. The action of $`a`$ on this common space is its completed action restricted to this space.

**Proof.** Completion preserves commutation. The action of $`a`$ preserves each polynomial kernel for $`b`$, hence also their union. Both positive gradings have finite dimensional polynomial kernels. Apply the lemma on commuting endomorphisms in both directions. $`\square`$
