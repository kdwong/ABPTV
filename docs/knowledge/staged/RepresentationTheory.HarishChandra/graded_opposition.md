---
id: harish_chandra.graded_opposition
title: Opposition from the two graded graphs
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.graded_graph
- harish_chandra.parabolic_splitting
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedOpposition
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.IsGradedBy.positive
  - Langlands.HarishChandra.Parabolic.graded_opposition
---

# Opposition from the two graded graphs

**Theorem.** Suppose $`a\in\mathfrak l^H`$ is central. If a
splitting over $`e`$ is graded by $`a`$, the kernel of its projection
is spanned by its positive real eigenvectors for
$`\mathrm{ad}(t(a))`$. Suppose further that
$`\mathfrak z_{\mathfrak g}(e(a))=e(\mathfrak l)`$ and that
$`\mathfrak g`$ is spanned by real eigenvectors of
$`\mathrm{ad}(e(a))`$. Two splittings over $`e`$ graded respectively
by $`a`$ and $`-a`$ are opposite.

**Proof.** The graph equality lifts each positive eigenvector
of the ambient algebra into the kernel of the projection.
Injectivity of the inclusion proves the eigenvalue equation before
inclusion. The resulting eigenvectors span the kernel by the same
graph equality. On the other side replace $`a`$ by $`-a`$.
The zero eigenspace lies in both parabolics by the centralizer
hypothesis. Positive and negative eigenspaces lie respectively in
the first and second parabolics. Hence the sum is the ambient
algebra. $`\square`$
