---
id: harish_chandra.graded_nontrivial
title: Nonzero radical for a noncentral grading
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.graded_graph
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedNontrivial
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.IsGradedBy.nontrivial
---

# Nonzero radical for a noncentral grading

**Lemma.** Suppose a splitting over $`e`$ is graded by $`a`$.
Assume the ambient algebra is spanned by real eigenvectors
of $`\mathrm{ad}e(a)`$ and that a Lie automorphism takes
$`e(a)`$ to $`-e(a)`$. If $`e(a)`$ is noncentral, the kernel of the
projection is nonzero.

**Proof.** Some eigenvector has nonzero bracket with $`e(a)`$,
since otherwise $`e(a)`$ commutes with a spanning set.
The vector has nonzero real eigenvalue. If this eigenvalue is
negative, apply the given automorphism. The resulting positive
eigenvector lifts, by the graded graph, to a nonzero element of
the projection kernel. $`\square`$
