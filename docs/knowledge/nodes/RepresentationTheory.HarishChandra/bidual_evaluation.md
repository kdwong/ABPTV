---
id: harish_chandra.bidual_evaluation
title: Evaluation into the finite bidual as a morphism of pair modules
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.simple_socle
- harish_chandra.hom_contragredient
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Duality.BidualEvaluation
  declarations:
  - Langlands.HarishChandra.bidual_evaluation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Evaluation into the finite bidual as a morphism of pair modules

**Proposition.** For an admissible algebraic pair module $`V`$, evaluation is a bijective pair morphism from $`V`$ to its finite bidual.

**Proof.** Evaluation intertwines the compact action by the two inverse actions, and the infinitesimal action by the two negative transposes. The compact orbit of each vector spans a finite-dimensional space, so that evaluation has values in the finite bidual. Existence and uniqueness of a representing vector for every finite functional on $`V^\vee`$ give bijectivity. $`\square`$
