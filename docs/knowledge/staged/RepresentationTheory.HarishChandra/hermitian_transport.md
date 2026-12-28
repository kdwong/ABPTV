---
id: harish_chandra.hermitian_transport
title: Transport of Hermitian duality
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.hermitian_duality
- harish_chandra.tensor_dual
- harish_chandra.pair_category
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianTransport
  declarations:
  - Langlands.HarishChandra.IsHermitianDuality.of_equiv
  - Langlands.HarishChandra.IsHermitianDuality.transport
---

# Transport of Hermitian duality

**Lemma.** Let $`V,W,F`$ be modules for the same pair. If a conjugate-linear isomorphism $`S:W\to F`$ intertwines the given real actions and $`a:F\to V^\vee`$ is an isomorphism of pair modules, then $`aS`$ is a Hermitian duality of $`W`$ with $`V`$. A Hermitian duality $`D:W\to V^\vee`$ pulls back along any isomorphism of pair modules $`F\to W`$.

**Proof.** The composite in the first assertion intertwines the given real actions. Evaluation on $`V`$ is invariant under the contragredient compact action and the infinitesimal action is the negative transpose. The second assertion follows by substituting the isomorphism in the first argument of the pairing. $`\square`$
