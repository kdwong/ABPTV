---
id: harish_chandra.real_compact_covariance
title: Extension of compact covariance from the real form
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_functions
- harish_chandra.compact_realization
- harish_chandra.invariant_coefficient
- unitary_shimura.harish_chandra_modules
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.RealCompactCovariance
  declarations:
  - Langlands.HarishChandra.Parabolic.real_compact_covariance
---

# Extension of compact covariance from the real form

**Lemma.** Let $`i:H\to K`$ be an algebraic homomorphism and let $`s:C_H\to H`$, $`r:C\to K`$ have Zariski dense images. Let $`\tau`$ be rational on $`F`$, and let $`g:K\to F`$ be regular, with finite-dimensional span of values. Suppose

$$
 g(i(s(h))r(k))=\tau(s(h))g(r(k))
 \qquad (h\in C_H,\space k\in C).
$$

Then $`g`$ is an $`H`$-equivariant compact section on $`K`$.

**Proof.** Fix $`h`$ and vary $`k`$. Left translation preserves regularity, so the stated covariance extends to all of $`K`$ by density. Fix an element of $`K`$ and vary $`h`$. Right translation and restriction along $`i`$ again preserve regularity, and the action is rational. Density in $`H`$ gives the full identity. $`\square`$
