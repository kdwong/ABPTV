---
id: harish_chandra.reductive_mean
title: Complete reducibility from an invariant normalized mean
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.conjugate_average
- unitary_shimura.harish_chandra_modules
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.ReductiveMean
  declarations:
  - Langlands.HarishChandra.reductive_of_mean
---

# Complete reducibility from an invariant normalized mean

**Theorem.** Let $`G`$ be a complex affine group. Suppose there
is a linear functional on its coordinate ring invariant under
left translation and carrying constant functions to their values.
Then $`G`$ is reductive.

**Proof.** Let $`W`$ be an invariant subspace of a finite-dimensional
rational representation $`V`$. Choose a linear projection $`P`$ onto
$`W`$ and take its conjugate average $`T`$. Left invariance gives
$`T\rho(k)=\rho(k)T`$. Every conjugate of $`P`$ takes its values in
$`W`$ and acts as the identity there. The same coefficient identities
hold after averaging because constants are preserved. Thus $`T`$
is a projection onto $`W`$ with invariant kernel. $`\square`$
