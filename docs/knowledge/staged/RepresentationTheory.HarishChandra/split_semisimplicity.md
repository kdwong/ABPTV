---
id: harish_chandra.split_semisimplicity
title: Semisimplicity of the complex span of split directions
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.complex_span_parts
- harish_chandra.relative_weights
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitSemisimplicity
  declarations:
  - Langlands.HarishChandra.Parabolic.semisimple_of_weight_span
  - Langlands.HarishChandra.Parabolic.HasRelativeWeights.complex_semisimple
---

# Semisimplicity of the complex span of split directions

**Lemma.** Let $`T`$ be an endomorphism of a finite dimensional complex vector space. If the eigenvectors span, $`T`$ is semisimple. In particular, if $`D\colon V\to\mathfrak g`$ has simultaneous real adjoint weights and $`\mathfrak g`$ is finite dimensional, every element of $`\mathrm{span}_{\mathbb C}D(V)`$ acts semisimply in the adjoint representation.

**Proof.** The product of the distinct linear factors corresponding to the eigenvalues of $`T`$ annihilates each eigenvector, hence the whole vector space. This polynomial is squarefree. A vector of simultaneous weight $`f`$ has eigenvalue $`f(x)+if(y)`$ for $`\mathrm{ad}(D x+iD y)`$. Every complex linear combination of split directions has the latter form, so the first assertion applies. $`\square`$
