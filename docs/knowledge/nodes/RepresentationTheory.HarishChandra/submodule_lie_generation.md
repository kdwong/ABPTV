---
id: harish_chandra.submodule_lie_generation
title: Finite generation and invariant subspaces of Lie modules
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.serre
- harish_chandra.pair_category
- harish_chandra.lie_generation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.SubmoduleLieGeneration
  declarations:
  - Langlands.HarishChandra.lie_generation_of_embedding
  - Langlands.HarishChandra.lie_restriction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite generation and invariant subspaces of Lie modules

**Lemma.** Every invariant subspace of a module for a finite-dimensional complex Lie algebra carries the restricted Lie action. If the module is finitely generated over the enveloping algebra, so is every Lie module admitting an injective morphism into it.

**Proof.** Restriction of linear maps preserves the defining relations of the Lie algebra. A morphism of Lie modules intertwines the enveloping algebra actions. The enveloping algebra is left Noetherian, so each submodule of a finitely generated module is finitely generated. $`\square`$
