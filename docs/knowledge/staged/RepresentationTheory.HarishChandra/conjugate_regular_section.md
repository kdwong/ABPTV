---
id: harish_chandra.conjugate_regular_section
title: Conjugate-linear maps on regular vector-valued functions
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_functions
- harish_chandra.compact_real_form
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.ConjugateRegularSection
  declarations:
  - Langlands.HarishChandra.regularFunctions.conjugate
---

# Conjugate-linear maps on regular vector-valued functions

**Lemma.** Suppose restriction of regular functions on $`K`$ to the compact real form $`r:C\to K`$ is closed under conjugation. If $`f:K\to E`$ is a regular vector-valued function with its values in a finite-dimensional subspace and $`D:E\to F`$ is conjugate linear, there exists such a regular function $`g:K\to F`$ with

$$
g(r(k))=D(f(r(k)))\qquad(k\in C).
$$

**Proof.** Choose a basis $`e_i`$ of a finite-dimensional subspace containing all values of $`f`$. Extend its coordinate forms to $`E`$, and write $`f=\sum_i f_i e_i`$ with each $`f_i`$ regular. Choose regular $`g_i`$ restricting to the conjugates of $`f_i`$ and put $`g=\sum_i g_iD(e_i)`$. This has the required values. $`\square`$
