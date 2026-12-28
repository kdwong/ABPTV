---
id: harish_chandra.restrict_to_face
title: Relative weights in a face centralizer
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.relative_eigenspaces
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RestrictToFace
  declarations:
  - Langlands.HarishChandra.Parabolic.HasRelativeWeights.restrict_to_face
---

# Relative weights in a face centralizer

**Proposition.** Suppose that the relative weights of $`D`$ lie on
the lines of the forms $`\gamma_i`$. Let $`z`$ be a point at which
exactly the form $`\gamma_r`$ vanishes. Let
$`j:\mathfrak l\hookrightarrow\mathfrak g`$ identify $`\mathfrak l`$
with the centralizer of $`D(z)`$. Suppose that
$`D=j\circ D_{\mathfrak l}`$. Then the relative weights of
$`D_{\mathfrak l}`$ lie on the single line of $`\gamma_r`$.

**Proof.** By selection of the zero eigenspace at $`z`$, the image
of $`j`$ is spanned by the simultaneous weight vectors of weights
$`\lambda`$ satisfying $`\lambda(z)=0`$. These weights are zero or
nonzero multiples of $`\gamma_r`$. Each vector has a unique
preimage under $`j`$. The preimage has the same weight since $`j`$
is an injective Lie homomorphism. $`\square`$
