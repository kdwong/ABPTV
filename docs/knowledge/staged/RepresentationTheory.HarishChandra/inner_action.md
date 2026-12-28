---
id: harish_chandra.inner_action
title: The action of an inner automorphism on a pair module
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_conjugation
- harish_chandra.pair_category
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.InnerAction
  declarations:
  - Langlands.HarishChandra.GK.inner_equiv
---

# The action of an inner automorphism on a pair module

**Lemma.** Let $`V`$ be an algebraic pair module with compact action $`\pi`$ and differential $`d`$. Let $`k\in K`$ and let $`V^k`$ have the two actions $`x\mapsto\pi(kxk^{-1})`$ and $`X\mapsto d(\mathrm{Ad}(k)X)`$. Then $`\pi(k):V\to V^k`$ is an isomorphism of pair modules.

**Proof.** The inverse linear map is $`\pi(k^{-1})`$. The group law gives $`\pi(k)\pi(x)=\pi(kxk^{-1})\pi(k)`$, and covariance gives $`\pi(k)d(X)=d(\mathrm{Ad}(k)X)\pi(k)`$. $`\square`$
