---
id: unitary_shimura.real_minimal_sum
title: The real subspace defining the compact projection
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.split_cartan
- unitary_shimura.restricted_interior
- unitary_shimura.restricted_perturbation
- harish_chandra.real_positive_space
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.RealMinimalSum
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.SplitCartan.real_minimal_sum
---

# The real subspace defining the compact projection

**Lemma.** Let $`A`$ be the split embedding and assume that the ambient
algebra is spanned by the positive and negative restricted weight
spaces and the centralizer of $`A`$. Let $`\sigma`$ be a conjugate-linear
Lie map fixing the split embedding. The sum of the positive radical
and the complexified split Cartan is stable under $`\sigma`$.

**Proof.** Choose an interior split direction. The lemma on
[[node:harish_chandra.real_positive_space|conjugation of the positive
spectral subspace]] applies to its adjoint action. The complex span of
the fixed split directions is stable by conjugate-linearity. $`\square`$
