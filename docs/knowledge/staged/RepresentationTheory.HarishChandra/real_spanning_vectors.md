---
id: harish_chandra.real_spanning_vectors
title: Fixed vectors spanning a family of real weight spaces
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.real_linear_sum
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealSpanningVectors
  declarations:
  - Langlands.HarishChandra.real_spanning_vectors
---

# Fixed vectors spanning a family of real weight spaces

**Lemma.** Let $`\sigma`$ be a conjugate-linear involution of a complex
vector space $`V`$ and let $`T\subseteq V`$ have the following property.
For $`v\in T`$ the two vectors $`v+\sigma v`$ and $`i(v-\sigma v)`$ belong
to $`T`$. Then the vectors in $`T`$ fixed by $`\sigma`$ span the same complex
subspace as $`T`$.

**Proof.** Both displayed vectors are fixed. Subtract $`i`$ times the
second from the first and divide by $`2`$ to recover $`v`$. $`\square`$
