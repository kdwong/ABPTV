---
id: harish_chandra.quotient_actions
title: Lie actions and endomorphisms on a common quotient
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.powers_morphism
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.QuotientActions
  declarations:
  - Langlands.HarishChandra.Jacquet.quotient_actions
  - Langlands.HarishChandra.Jacquet.graded_image
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Lie actions and endomorphisms on a common quotient

**Lemma.** Let $`W`$ carry a complex Lie action $`\delta`$ of $`\mathfrak u`$ and a linear endomorphism $`B`$. For each subspace $`L`$ stable under these operators there exist actions of $`\mathfrak u`$ and of $`B`$ on $`W/L`$ making the projection equivariant. For a surjective intertwining map, any specified commutator identity $`[B,\delta(X)]=c\delta(X)`$ descends.

**Proof.** Stability makes the formulas on residue classes independent of representatives. The linearity and Lie identities hold after precomposition with the projection, which is onto. The same argument applies to the commutator. $`\square`$
