---
id: harish_chandra.pair_conjugation
title: Composition and inner automorphisms of algebraic pairs
kind: definition
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_embedding
- harish_chandra.inner_coordinates
- unitary_shimura.harish_chandra_modules
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairConjugation
  declarations:
  - Langlands.HarishChandra.PairEmbedding.comp
  - Langlands.HarishChandra.PairEmbedding.inner
---

# Composition and inner automorphisms of algebraic pairs

**Definition.** The composite of two closed embeddings of algebraic Harish-Chandra pairs is obtained by composing the group maps, infinitesimal maps, and compact differentials, with pullback of functions in the reverse order. For $`k\in K`$ the inner automorphism $`c_k`$ of $`(\mathfrak g,K)`$ has group map $`x\mapsto kxk^{-1}`$ and Lie map $`\mathrm{Ad}(k)`$.

**Verification.** The defining tangent identity of the algebraic pair supplies the pullback of regular functions under conjugation and the compatible compact differential. The inverse conjugation gives surjectivity on functions. All further compatibility identities follow on evaluation at points or by injectivity of the compact Lie embedding. $`\square`$
