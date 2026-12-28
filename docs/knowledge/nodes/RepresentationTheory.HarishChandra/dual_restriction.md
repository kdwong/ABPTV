---
id: harish_chandra.dual_restriction
title: Finite duals of submodules
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_actions
- harish_chandra.pair_category
- harish_chandra.hom_contragredient
- harish_chandra.dual_separation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualRestriction
  declarations:
  - Langlands.HarishChandra.dual_restriction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite duals of submodules

**Lemma.** For every submodule $`C`$ of a rational pair module $`V`$, restriction induces a surjection $`V^\vee\to C^\vee`$ intertwining the Lie algebra actions, with kernel $`V^\vee\cap C^\perp`$.

**Proof.** Restriction is the finite transpose of the inclusion. Choose a $`K`$-equivariant retraction $`V\to C`$ by complete reducibility. Composing a finite functional with the retraction gives a finite extension, since the transpose is $`K`$-equivariant. The kernel follows from the evaluation formula. $`\square`$
