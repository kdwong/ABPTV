---
id: harish_chandra.quotient_lie_generation
title: A quotient of a finitely generated Lie module is finitely generated
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.lie_generation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.QuotientLieGeneration
  declarations:
  - Langlands.HarishChandra.lie_generation_of_surjection
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A quotient of a finitely generated Lie module is finitely generated

**Lemma.** If a surjective linear map intertwines Lie algebra actions and the source is finitely generated over the enveloping algebra, the target is finitely generated over the same enveloping algebra.

**Proof.** Take the image of a finite generating set. The inverse image of any invariant subspace containing the image contains the original generating set. $`\square`$
