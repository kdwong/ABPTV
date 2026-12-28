---
id: harish_chandra.completed_grading
title: The grading on the inverse limit
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.finite_grading
- harish_chandra.jacquet_lifting
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.CompletedGrading
  declarations:
  - Langlands.HarishChandra.Jacquet.completedGrading
  - Langlands.HarishChandra.Jacquet.finiteJacquet
  - Langlands.HarishChandra.Jacquet.weightSpace_iff
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The grading on the inverse limit

**Definition.** The completed grading acts in each quotient by the induced grading. Denote its locally finite part by $`J_a`$.

**Lemma.** The space of vectors satisfying the eigenvector congruences of exponent $`\chi`$ in all degrees is the $`\chi`$-eigenspace of the completed grading.

**Proof.** All grading operators on the quotients commute with the transition maps, by evaluation on representatives. Equality in the inverse limit is equality in every quotient. $`\square`$
