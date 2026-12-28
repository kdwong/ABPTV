---
id: harish_chandra.conjugate_parabolic
title: The conjugate parabolic with transported Levi action
kind: definition
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_conjugation
- harish_chandra.parabolic_splitting
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ConjugateParabolic
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.conjugate
---

# The conjugate parabolic with transported Levi action

**Definition.** Let $`A`$ be a splitting of a parabolic with ambient inclusion $`j`$ and Levi embedding $`e`$. For $`k\in K`$, the conjugated parabolic $`kAk^{-1}`$ has inclusions $`\mathrm{Ad}(k)j`$ and $`c_k e`$, where $`c_k`$ is conjugation on the ambient pair. The abstract parabolic, Levi, Levi projection and section are retained. The inducing representation and its character are thus evaluated on the original abstract Levi, with the new embedding.

**Verification.** The compact compatibility is the conjugation identity. Apply $`\mathrm{Ad}(k^{-1})`$ to the sum and intersection conditions and use the original splitting. The Levi projection and splitting are unchanged, so the identities between these maps persist. $`\square`$
