---
id: harish_chandra.stabilizer_vanishing
title: Regular functions on the full stabilizer from the compact form
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.stabilizer_dense
- harish_chandra.fixing_closure
- harish_chandra.closed_point
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.StabilizerVanishing
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.stabilizer_vanishing
---

# Regular functions on the full stabilizer from the compact form

**Corollary.** Assume the compact orbit condition of the
stabilizer density theorem. Every regular function on $`K`$ which
vanishes on the real compact pointwise stabilizer of $`S`$ vanishes
on the full complex pointwise stabilizer of $`S`$.

**Proof.** Form the algebraic closure of the real compact
stabilizer using its vanishing ideal. It contains the complex
stabilizer by the density theorem. Evaluate the given function
at a point of this closed subgroup. $`\square`$
