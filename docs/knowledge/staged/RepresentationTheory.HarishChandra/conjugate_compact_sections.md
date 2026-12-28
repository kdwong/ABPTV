---
id: harish_chandra.conjugate_compact_sections
title: Conjugation of equivariant compact sections
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.conjugate_regular_section
- harish_chandra.real_compact_covariance
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.ConjugateCompactSections
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactSection.conjugate
---

# Conjugation of equivariant compact sections

**Proposition.** Let $`i:H\to K`$ be an algebraic homomorphism and let the dense compact forms $`s:C_H\to H`$ and $`r:C\to K`$ satisfy $`i(s(C_H))\subseteq r(C)`$. Suppose the regular restrictions to $`r(C)`$ are closed under complex conjugation. Let $`\tau,\eta`$ be rational representations of $`H`$ on $`E,F`$. Let $`D:E\to F`$ be conjugate linear and intertwine the actions of $`C_H`$. Each compact section $`f`$ for $`\tau`$ gives a compact section $`g`$ for $`\eta`$ such that $`g(r(k))=D(f(r(k)))`$ for every $`k\in C`$.

**Proof.** Extend the conjugated function using the lemma on conjugate-linear maps. For $`h\in C_H`$ choose $`c\in C`$ with $`r(c)=i(s(h))`$. Apply the equality at $`ck`$ and the covariance of $`f`$. This gives $`g(i(s(h))r(k))=\eta(s(h))g(r(k))`$. Extension of real compact covariance proves the assertion. $`\square`$
