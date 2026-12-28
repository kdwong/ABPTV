---
id: harish_chandra.compact_form_restriction
title: Density and conjugation for the algebraic compact realization
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_real_form
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactFormRestriction
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.dense_points
  - Langlands.HarishChandra.Jacquet.CompactRealForm.conjugate_points
---

# Density and conjugation for the algebraic compact realization

**Lemma.** For the compact real form used in the standard module theorems, its points are Zariski dense and complex conjugation preserves the restricted regular functions.

**Proof.** Equality at each real compact point gives equality of the restricted continuous functions, and the restriction is injective. The assertion on conjugation is the pointwise form of stability of the restriction algebra. $`\square`$
