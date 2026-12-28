---
id: harish_chandra.ambient_cartan_weights
title: Simultaneous Cartan weights on the ambient Lie algebra
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.cartan_weight_span
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.AmbientCartanWeights
  declarations:
  - Langlands.HarishChandra.Jacquet.ambient_cartan_weights
---

# Simultaneous Cartan weights on the ambient Lie algebra

**Lemma.** Let $`j:\mathfrak s\to\mathfrak g`$ be a complex Lie
homomorphism, with $`\mathfrak s`$ semisimple and both Lie algebras
finite-dimensional. Assume that $`\mathfrak g`$ is the sum of
$`j(\mathfrak s)`$ and its centralizer. Let $`\mathfrak t`$ be a Cartan
subalgebra of $`\mathfrak s`$. There exists a basis of $`\mathfrak g`$
of simultaneous eigenvectors for $`\mathrm{ad}j(H)`$,
$`H\in\mathfrak t`$.

**Proof.** The images of the root spaces, including the zero weight
space, span the first summand and consist of simultaneous eigenvectors
and zero. The second summand is in the common kernel. Extract a basis
from this spanning set. $`\square`$
