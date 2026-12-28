---
id: harish_chandra.relative_eigenspaces
title: Selecting the positive and zero relative weights
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.relative_weights
- harish_chandra.select_eigenspace
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RelativeWeights
  declarations:
  - Langlands.HarishChandra.Parabolic.HasRelativeWeights.real_spectrum
  - Langlands.HarishChandra.Parabolic.HasRelativeWeights.eigenspace_le
  - Langlands.HarishChandra.Parabolic.HasRelativeWeights.positive_le
  - Langlands.HarishChandra.Parabolic.HasRelativeWeights.centralizer_le
---

# Selecting the positive and zero relative weights

**Lemma.** Suppose the relative weights of $`D`$ lie on the lines
of the real forms $`\gamma_i`$. At every $`v`$ the adjoint action of
$`D(v)`$ is diagonalizable with real eigenvalues. A subspace $`U`$
contains its $`c`$-eigenspace for $`c\in\mathbb R`$ if it contains
the simultaneous eigenvectors in the defining family whose
weights take the value $`c`$ at $`v`$. In particular a subspace
contains $`\mathfrak n(D(v))`$ if it contains those with
$`\lambda(v)>0`$. It contains $`\mathfrak z_{\mathfrak g}(D(v))`$
if it contains those with $`\lambda(v)=0`$.

**Proof.** The simultaneous eigenvectors span and have the real
eigenvalues $`\lambda(v)`$ at $`v`$. Select one eigenspace by the
preceding lemma, using existence of the indicated joint weight
as the predicate. For the positive assertion take the sum over
$`c>0`$, and for the centralizer take $`c=0`$. $`\square`$
