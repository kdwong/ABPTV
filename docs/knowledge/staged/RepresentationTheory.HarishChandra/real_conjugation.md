---
id: harish_chandra.real_conjugation
title: Canonical conjugation of a complexification
kind: definition
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.real_directions_span
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealConjugation
  declarations:
  - Langlands.HarishChandra.realConjugation
---

# Canonical conjugation of a complexification

**Definition.** For a real vector space $`V`$, let $`\sigma`$ be the conjugate-linear map on $`\mathbb C\otimes_{\mathbb R}V`$ induced by complex conjugation on the first factor and the identity on the second. Thus $`\sigma(z\otimes v)=\overline z\otimes v`$ for every $`z\in\mathbb C`$ and $`v\in V`$.
