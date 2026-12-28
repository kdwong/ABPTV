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

**Lemma.** Let $`\tau`$ be a conjugate-linear involution preserving the Lie bracket on a finite dimensional complex Lie algebra $`\mathfrak g`$. Then

$$
 \mathrm{Re}\kappa(\tau X,\tau Y)=\mathrm{Re}\kappa(X,Y),
 \qquad
 \mathrm{Re}\kappa(X,\tau Y)=\mathrm{Re}\kappa(Y,\tau X).
$$

**Proof.** On the underlying real vector space, $`\mathrm{ad}(\tau X)\mathrm{ad}(\tau Y)`$ and $`\mathrm{ad}(X)\mathrm{ad}(Y)`$ are conjugate by $`\tau`$. Taking real traces proves the first formula. Apply it with $`\tau Y`$ in the second argument and use symmetry of the Killing form to obtain the second formula. $`\square`$
