---
id: harish_chandra.twisted_killing_metric
title: Separation on the derived algebra by the twisted Killing form
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.real_killing_transport
- harish_chandra.derived_killing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.TwistedKillingMetric
  declarations:
  - Langlands.HarishChandra.Jacquet.twisted_killing_metric
---

# Separation on the derived algebra by the twisted Killing form

**Lemma.** Let $`\mathfrak g`$ be a finite dimensional reductive complex Lie algebra and $`\tau`$ a conjugate-linear Lie algebra involution. If $`\mathrm{Re}\kappa(X,\tau X)\leq 0`$ for every $`X`$, then

$$
 T(X,Y)=-\mathrm{Re}\kappa(X,\tau Y)
$$

is a positive semidefinite real symmetric bilinear form whose restriction to $`[\mathfrak g,\mathfrak g]`$ is positive definite.

**Proof.** Symmetry follows from invariance of the real part of the Killing form under $`\tau`$. If $`T(X,X)=0`$, the Cauchy–Schwarz inequality gives $`T(Y,X)=0`$ for all $`Y`$. Evaluating also at $`iY`$ gives $`\kappa(Y,\tau X)=0`$. Equivalently, by symmetry of $`T`$, evaluating at $`\tau Y`$ and $`\tau(iY)`$ in the second argument gives $`\kappa(X,Y)=0`$. The Killing radical meets the derived algebra trivially. $`\square`$
