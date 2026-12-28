---
id: harish_chandra.noncompact_killing_sign
title: The Killing form on the noncompact summand
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_negative_stability
- harish_chandra.cartan_critical
- harish_chandra.trace_real_structure
- harish_chandra.osborne_killing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.NoncompactKillingSign
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.noncompact_nonnegative
---

# The Killing form on the noncompact summand

**Proposition.** Let $\theta$ be an involution whose fixed subspace is the complexified compact algebra and whose negative eigenspace $\mathfrak p$ lies in the derived algebra of a complex reductive Lie algebra $\mathfrak g$. Suppose $\sigma$ is a conjugation respecting Lie brackets and commuting with the real compact action. The given compact directions are real and span the compact Lie algebra over $\mathbb C$. Fix $H\in\mathfrak p$ with $\sigma H=H$. If $\operatorname{Re}\kappa(Y,Y)\ge0$ for every real $Y\in\mathfrak p$ commuting with $H$, then this holds for every real $Y\in\mathfrak p$.

**Proof.** Choose $k$ at which $\operatorname{Re}\kappa(H,\operatorname{Ad}(k^{-1})Y)$ is maximal on the compact real group. Every translate in this orbit is real and lies in $\mathfrak p$. For each real compact direction $Z$, the trace of $\operatorname{ad}(H)\operatorname{ad}([Z,\operatorname{Ad}(k^{-1})Y])$ is real since the endomorphism commutes with conjugation. The critical point criterion therefore gives $[H,\operatorname{Ad}(k^{-1})Y]=0$. Apply the hypothesis to the translate and use invariance of the Killing form. $\square$
