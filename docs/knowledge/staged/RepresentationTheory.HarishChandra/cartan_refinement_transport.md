---
id: harish_chandra.cartan_refinement_transport
title: Transport of Cartan refinements and adapted compact directions
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.cartan_refinement
- harish_chandra.compact_form
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanRefinementTransport
  declarations:
  - Langlands.HarishChandra.Jacquet.IsCartanRefinement.transport
  - Langlands.HarishChandra.Casimir.IsAdapted.transport
  - Langlands.HarishChandra.transport_normalizer
---

# Transport of Cartan refinements and adapted compact directions

**Lemma.** Let $`\theta`$ be a complex Lie algebra automorphism.
Transport an embedding $`j`$ of a semisimple summand and an
embedding $`i`$ of a nilradical by composing with $`\theta`$.
A Cartan refinement for $`j,i`$ is then a refinement for the
transported embeddings, with the same abstract Cartan and
positive root spaces. The normalizer of the image of $`i`$ maps
into the normalizer of the new image. If $`\theta`$ fixes the
compact algebra pointwise, an adapted system of compact and
noncompact vectors remains adapted on applying $`\theta`$ to the
noncompact vectors alone, with the same bracket constants.

**Proof.** Apply $`\theta`$ to the equations for the positive
root spaces, split directions and the normalizer. Regularity
of the abstract Cartan element does not involve the embedding.
For a compact vector $`U`$, the mixed bracket is transported by
$`[U,\theta X]=\theta[U,X]`$, and all the remaining conditions
on the compact vectors and coefficients are unchanged.
$`\square`$
