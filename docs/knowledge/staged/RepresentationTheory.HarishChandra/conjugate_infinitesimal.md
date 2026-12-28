---
id: harish_chandra.conjugate_infinitesimal
title: Infinitesimal equivariance by evaluation on the real parabolic
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_form_restriction
- harish_chandra.compact_conjugate_differential
- harish_chandra.real_compact_equivalence
- harish_chandra.compact_realization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.ConjugateInfinitesimal
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.conjugate_infinitesimal
---

# Infinitesimal equivariance by evaluation on the real parabolic

**Lemma.** Let $`V,W`$ be two algebraic pair modules. Suppose $`S:V\to W`$ intertwines the compact real form, is conjugate linear, and satisfies the indicated evaluation equation for a linear map $`q`$. Suppose the compact translates of $`q`$ separate $`W`$. Let $`U`$ be a set of real infinitesimal directions. Assume every compact conjugate of $`X\in U`$ is of the form

$$
Y+\sum_j a_j Z_j,\qquad a_j\in\mathbb R,
$$

where $`Z_j`$ are the given compact directions and $`Y`$ belongs to a set on which $`q(Y Sv)=q(S(Y v))`$ holds for every $`v`$. Then $`S(Xv)=X Sv`$ for every $`X\in U`$.

**Proof.** By the differential lemma $`S`$ commutes with each $`Z_j`$ and hence with their real linear combinations. Apply $`q`$ after translating $`S(Xv)-X Sv`$ by a real compact element. Covariance replaces $`X`$ by its conjugate, so the evaluation of the difference vanishes by the assumed decomposition. Density extends this to every compact algebraic translate. Separation proves the assertion. $`\square`$
