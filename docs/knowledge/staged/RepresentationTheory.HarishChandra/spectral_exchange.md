---
id: harish_chandra.spectral_exchange
title: Exchange of the two spectral subspaces
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.three_signs
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.SpectralExchange
  declarations:
  - Langlands.HarishChandra.Parabolic.spectral_exchange
---

# Exchange of the two spectral subspaces

**Lemma.** Let $`D`$ be an endomorphism of a complex vector space
and let $`a`$ be an invertible linear map with $`aD=-Da`$.
If the positive and negative spectral subspaces of $`D`$ are the
spans of $`N`$ and $`M`$, respectively, then
$`\mathrm{span}(aN)=\mathrm{span}(M)`$.

**Proof.** The map $`a`$ sends the $`\lambda`$-eigenspace into the
$`-\lambda`$-eigenspace. Applying $`a^{-1}`$ proves equality. Sum
over all $`\lambda`$ of strictly positive real part. $`\square`$
