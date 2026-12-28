---
id: harish_chandra.integral_positive_change
title: Replacing a positive grading by an integral grading
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.select_eigenspace
- harish_chandra.positive_part
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.IntegralPositiveChange
  declarations:
  - Langlands.HarishChandra.Parabolic.integral_positive_change
---

# Replacing a positive grading by an integral grading

**Lemma.** Suppose $\mathfrak g$ is spanned by simultaneous eigenvectors of $\operatorname{ad}H$ and $\operatorname{ad}T$ with respective eigenvalues $r\in\mathbb R$ and $n\in\mathbb Z$ satisfying $r>0$ if and only if $n>0$. Then $\mathfrak n_T=\mathfrak n_H$. Every positive eigenvalue of $\operatorname{ad}T$ is a positive integer.

**Proof.** Each eigenspace of either operator is spanned by the simultaneous vectors with that eigenvalue. The equivalence of the two signs proves both inclusions, and a nonzero eigenspace of $\operatorname{ad}T$ contains a nonzero member of the stated family. $\square$
