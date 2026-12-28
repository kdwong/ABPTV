---
id: harish_chandra.positive_preimage
title: Positive subspaces and embedded semisimple gradings
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.positive_brackets
- harish_chandra.relative_eigenspaces
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PositivePreimage
  declarations:
  - Langlands.HarishChandra.Parabolic.positive_preimage
  - Langlands.HarishChandra.Parabolic.HasRelativeWeights.restrict_centralizer
---

# Positive subspaces and embedded semisimple gradings

**Lemma.** Suppose $`j\colon\mathfrak l\hookrightarrow\mathfrak g`$ is an injective Lie homomorphism and $`A\in\mathfrak l`$ acts semisimply on the finite dimensional complex Lie algebra $`\mathfrak l`$. Then

$$
 j^{-1}(\mathfrak n_{jA})=\mathfrak n_A .
$$

Suppose further that $`D\colon V\to\mathfrak g`$ is a family with simultaneous real weights on specified lines, that $`D=jD_L`$, and that $`j\mathfrak l`$ is the centralizer of $`Dz`$ for some $`z\in V`$. Then the family $`D_L`$ has simultaneous real weights on the same lines, with some of the lines possibly absent.

**Proof.** Decompose a vector of $`\mathfrak l`$ into its sum over positive real eigenvalues and its sum over all remaining eigenvalues. Their images belong to the corresponding disjoint spectral subspaces. If the image belongs to the first, the second sum vanishes by injectivity. Conversely the image of every positive eigenvector has the same positive eigenvalue. For the second assertion, the ambient zero eigenspace at $`Dz`$ is spanned by the simultaneous weight vectors whose weights vanish at $`z`$. Pull them back by $`j`$. $`\square`$
