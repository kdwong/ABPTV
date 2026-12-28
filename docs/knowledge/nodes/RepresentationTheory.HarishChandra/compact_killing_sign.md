---
id: harish_chandra.compact_killing_sign
title: Nonpositivity of the Killing form on real compact directions
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.real_trace_complex
- harish_chandra.compact_positive
- harish_chandra.change_compact_directions
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CompactKillingSign
  declarations:
  - Langlands.HarishChandra.Casimir.skew_square_trace
  - Langlands.HarishChandra.Jacquet.CompactRealForm.killing_nonpositive
---

# Nonpositivity of the Killing form on real compact directions

**Lemma.** If a real endomorphism $S$ of a finite dimensional inner product space is skew-adjoint, then $\operatorname{tr}(S^2)\le0$. In a Harish-Chandra pair with compact real form, $\operatorname{Re}\kappa(X,X)\le0$ on the real span of the embedded compact directions.

**Proof.** In an orthonormal basis $(e_j)$ one has
$$
 \operatorname{tr}(S^2)=\sum_j\langle e_j,S^2e_j\rangle
 =-\sum_j\|S e_j\|^2 .
$$
Lift $X$ to the real span of the compact Lie directions and adjoin its lift to the given family. The compact metric theorem applied to the adjoint representation makes the real transpose of $\operatorname{ad}X$ skew-adjoint. Its square has trace $2\operatorname{Re}\kappa(X,X)$ by the two trace identities. This proves the assertion. $\square$
