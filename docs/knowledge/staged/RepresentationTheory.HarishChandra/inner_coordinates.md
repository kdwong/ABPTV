---
id: harish_chandra.inner_coordinates
title: Regular coordinates and tangent maps for conjugation
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- unitary_shimura.harish_chandra_modules
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.InnerCoordinates
  declarations:
  - Langlands.HarishChandra.conjugation_coordinates
  - Langlands.HarishChandra.conjugation_tangent
---

# Regular coordinates and tangent maps for conjugation

**Lemma.** For each $`k`$ in the compact algebraic group of an algebraic pair, conjugation by $`k`$ has a surjective pullback on the coordinate ring. Its differential is a Lie homomorphism whose composition with the compact embedding equals the restriction of $`\mathrm{Ad}(k)`$.

**Proof.** The definition of conjugate tangent at the zero tangent supplies a regular representative of $`f(kxk^{-1})`$ for every regular $`f`$. Uniqueness on points makes this assignment an algebra homomorphism. Apply the same construction with $`k^{-1}`$ to get surjectivity. For an arbitrary tangent the compatibility of the pair supplies its image, uniquely determined by the compact embedding. Additivity, homogeneity and preservation of brackets follow by applying the embedding. $`\square`$
