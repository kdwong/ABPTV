---
id: unitary_shimura.root_presentation
title: Construction of the Cartan presentation from root data
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_root_data
- unitary_shimura.cartan_presentation
- unitary_shimura.root_iwasawa
- unitary_shimura.minimal_relative_weights
- unitary_shimura.regular_centralizer
- harish_chandra.relative_adapted
- harish_chandra.nonnegative_projection
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RootPresentation
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanRootData.presentation
---

# Construction of the Cartan presentation from root data

**Theorem.** Let $`\mathfrak g`$ be a complex reductive Lie algebra and let a compatible Cartan refinement be given for a pair of opposite real parabolic splittings. Assume the minimal radical has a strictly positive real split grading and $`\theta`$ is a complex linear Lie algebra involution fixing the compact algebra and negating the real split subspace. Suppose there is a compact real form with infinitesimal directions spanning the complex compact algebra. Let a real conjugation of $`\mathfrak g`$ fix those infinitesimal directions and all compact real translates of the split subspace. The given root data extend to a Cartan presentation. The extension has the same compact real group image and the ambient integral grading is the image of the Levi grading.

**Proof.** Use the common integral Iwasawa grading theorem to construct both Iwasawa decompositions. Apply the construction of adapted directions to the regular real split element. It preserves the compact real group image. Each resulting difference of directions has nonnegative weight. The zero eigenspace of the regular element centralizes the full split subspace and hence the parabolic grading. Its positive eigenspaces sum to the prescribed minimal radical. The nonnegative projection lemma places each difference in the parabolic and its projection in the normalizer of the minimal Levi radical. The split coordinates, absolute roots and reflection representatives remain unchanged. $`\square`$
