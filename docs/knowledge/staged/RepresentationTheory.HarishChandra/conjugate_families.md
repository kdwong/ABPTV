---
id: harish_chandra.conjugate_families
title: Conjugate-linear equivalence in compact realizations
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.conjugate_infinitesimal
- harish_chandra.real_compact_equivalence
- harish_chandra.is_compact_family
- harish_chandra.compact_compatibility
- harish_chandra.compact_form_restriction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.ConjugateFamilies
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.real_conjugate_equiv
---

# Conjugate-linear equivalence in compact realizations

**Proposition.** Fix a compact real form $`C`$ of $`K`$ and a Zariski dense real subgroup of the compact Levi group mapping into $`C`$. Consider two compact realizations for the same parabolic. Suppose that a conjugate-linear isomorphism $`D`$ of the inducing spaces intertwines the real compact Levi and the normalized actions of every $`Y\in\mathfrak p_0`$. Suppose also that each $`\mathrm{Ad}(k)X`$, for $`k\in C`$ and $`X\in\mathfrak g_0`$, is the sum of an element of $`\mathfrak p_0`$ and a real linear combination of the prescribed compact directions. Then there exists a conjugate-linear isomorphism $`S`$ of the induced spaces intertwining $`C`$ and $`\mathfrak g_0`$ and satisfying $`qS=Dp`$, where $`p,q`$ are the evaluations at the identity.

**Proof.** The compact section theorem and pointwise conjugation give $`S`$ with $`qS=Dp`$ and the asserted compact equivariance. For $`Y\in\mathfrak p_0`$, the normalized evaluation laws and the hypothesis on $`D`$ give $`qS\sigma(Y)=q\sigma'(Y)S`$. The infinitesimal assertion now follows by differentiation in the compact directions and separation by real translates of $`q`$. $`\square`$
