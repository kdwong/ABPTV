---
id: harish_chandra.real_killing_transport
title: Invariance of the real part of the complex Killing form under conjugation
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.real_trace_complex
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealKillingTransport
  declarations:
  - Langlands.HarishChandra.Jacquet.real_killing_transport
  - Langlands.HarishChandra.Jacquet.twisted_killing_symmetric
---

# Invariance of the real part of the complex Killing form under conjugation

**Lemma.** Let $\tau$ be a conjugate-linear involution preserving the Lie bracket on a finite dimensional complex Lie algebra $\mathfrak g$. Then
$$
 \operatorname{Re}\kappa(\tau X,\tau Y)=\operatorname{Re}\kappa(X,Y),
 \qquad
 \operatorname{Re}\kappa(X,\tau Y)=\operatorname{Re}\kappa(Y,\tau X).
$$

**Proof.** On the underlying real vector space, $\operatorname{ad}(\tau X)\operatorname{ad}(\tau Y)$ and $\operatorname{ad}(X)\operatorname{ad}(Y)$ are conjugate by $\tau$. Taking real traces proves the first formula. Apply it with $\tau Y$ in the second argument and use symmetry of the Killing form to obtain the second formula. $\square$
