---
id: harish_chandra.trace_with_kernel
title: Two traces with a complementary subspace in the kernel
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.trace_direct_sum
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.TraceWithKernel
  declarations:
  - Langlands.HarishChandra.Parabolic.trace_with_kernel
---

# Two traces with a complementary subspace in the kernel

**Lemma.** Let $V=U\oplus W\oplus Z$ be a finite-dimensional
complex vector space and $D$ an endomorphism preserving $U,W$
and annihilating $Z$. If $\operatorname{tr}D=0$, then
$$
  \operatorname{tr}(D|_U)=\operatorname{tr}((-D)|_W).
$$

**Proof.** The trace on the sum of the first two subspaces is
the sum of the two traces. The trace on the third summand is
zero. The assertion follows by additivity. $\square$
