---
id: harish_chandra.minimal_weight_sign
title: Nonnegative parabolic degree of every minimal root
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_roots
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.MinimalWeightSign
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.minimal_weight_sign
---

# Nonnegative parabolic degree of every minimal root

**Lemma.** Let $`a`$ be a central element of the Levi algebra.
Let $`V`$ be the span of homogeneous vectors of positive degree
in the parabolic nilradical and of a subset of the Levi.
Every eigenvalue of $`\mathrm{ad}a`$ on $`V`$ is real and
nonnegative.

**Proof.** The given spanning set consists of eigenvectors
with positive real eigenvalues and eigenvectors with eigenvalue
zero. If $`\lambda`$ is any other eigenvalue, $`V`$ is contained
in the sum of the eigenspaces with eigenvalues distinct from
$`\lambda`$. This sum has zero intersection with the
$`\lambda`$-eigenspace by independence of distinct eigenspaces.
This is a contradiction. $`\square`$
