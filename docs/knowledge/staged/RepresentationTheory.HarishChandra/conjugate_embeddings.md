---
id: harish_chandra.conjugate_embeddings
title: Conjugation of the ranges of two Lie embeddings
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_conjugation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.ConjugateEmbeddings
  declarations:
  - Langlands.HarishChandra.conjugate_embeddings
---

# Conjugation of the ranges of two Lie embeddings

**Lemma.** Suppose that $`i:\mathfrak a\to\mathfrak g`$ and $`j:\mathfrak b\to\mathfrak g`$ are injective Lie homomorphisms. If $`\mathrm{Ad}(k)`$ sends the range of $`i`$ into that of $`j`$ and $`\mathrm{Ad}(k^{-1})`$ sends the range of $`j`$ into that of $`i`$, there is a Lie isomorphism $`u:\mathfrak a\to\mathfrak b`$ satisfying $`\mathrm{Ad}(k)i=ju`$.

**Proof.** For $`X\in\mathfrak a`$ define $`uX`$ to be the unique preimage of $`\mathrm{Ad}(k)iX`$ under $`j`$. Injectivity of $`j`$ gives linearity and compatibility with the bracket. Applying the same construction to $`k^{-1}`$ gives the inverse. $`\square`$
