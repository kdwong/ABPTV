---
id: harish_chandra.prescribe_endpoints
title: A prescribed long value in two independent realizations
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.prescribe_long
- harish_chandra.standard_transport
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.PrescribeEndpoints
  declarations:
  - Langlands.HarishChandra.IsStandardSystem.prescribe_endpoints
---

# A prescribed long value in two independent realizations

**Theorem.** Let $`D`$ be a standard rational system with initial
chamber $`s`$ and final chamber $`t`$. Suppose $`D_{st}`$ spans the full
intertwining line. Let $`a,b`$ be identifications of the compact
realizations at $`s,t`$ with arbitrary modules $`I,O`$, respectively.
For every nonzero intertwiner $`T:I\to O`$ there is a standard
system $`F`$ such that $`bF_{st}a^{-1}=T`$, subject to $`Ta=b`$
if $`s=t`$.

**Proof.** The intertwiner $`b^{-1}Ta`$ is nonzero. It is the
identity in the case $`s=t`$. Apply the theorem on prescribing a
long value in the compact realization and compose the resulting
equality with the two identifications. $`\square`$
