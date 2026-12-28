---
id: harish_chandra.commuting_finite
title: Local finiteness for a commuting endomorphism
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.finite_grading
- harish_chandra.jacquet_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.CommutingFinite
  declarations:
  - Langlands.HarishChandra.Jacquet.finiteFor_le_of_commute
  - Langlands.HarishChandra.Jacquet.finiteFor_eq_of_commute
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Local finiteness for a commuting endomorphism

**Lemma.** Let $`A,B`$ commute. Suppose $`\ker p(A)`$ is finite dimensional for every nonzero polynomial $`p`$. Every $`A`$-finite vector is then $`B`$-finite. If the same hypothesis holds with $`A`$ replaced by $`B`$, the two locally finite parts coincide.

**Proof.** A vector killed by $`p(A)`$ belongs to a finite dimensional $`B`$-stable subspace, since $`B`$ commutes with $`p(A)`$. The characteristic polynomial of the restriction of $`B`$ to that subspace annihilates the vector. Interchange $`A,B`$ for the second assertion. $`\square`$
