---
id: harish_chandra.compact_lift
title: Transposition for the compact action
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.dual_separation
- unitary_shimura.smooth_locally_finite_intertwiner_lifting
- harish_chandra.tensor_dual
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Duality.CompactLift
  declarations:
  - Langlands.HarishChandra.finite_pullback
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Transposition for the compact action

**Lemma.** For any complex representation $`V`$ of a group $`K`$, the transpose of a $`K`$-endomorphism preserves the finite contragredient.

**Proof.** The transpose maps each finite-dimensional invariant subspace of $`V^*`$ to a finite-dimensional invariant subspace. $`\square`$

This applies in particular to the endomorphisms obtained by
[[node:unitary_shimura.smooth_locally_finite_intertwiner_lifting|equivariant lifting]] through quotient maps of semisimple representations.
