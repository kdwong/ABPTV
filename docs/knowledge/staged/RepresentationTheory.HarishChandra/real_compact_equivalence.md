---
id: harish_chandra.real_compact_equivalence
title: Conjugate-linear equivalence of the compact realizations
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.conjugate_compact_sections
- harish_chandra.conjugate_evaluations
- harish_chandra.is_compact_family
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.RealCompactEquivalence
  declarations:
  - Langlands.HarishChandra.Parabolic.real_compact_equivalence
---

# Conjugate-linear equivalence of the compact realizations

**Proposition.** Use a common algebraic compact inclusion $`i:H\to K`$ and dense compact forms satisfying the hypotheses of the proposition on conjugation of compact sections. Suppose $`p:V\to E`$ and $`q:W\to F`$ are evaluations realizing all algebraic compact sections, with rational actions and separating translates. Let $`D:E\to F`$ be an antilinear equivalence intertwining the real compact Levi. Then there is an antilinear equivalence $`S:V\to W`$ intertwining the real compact group and satisfying $`qS=Dp`$.

**Proof.** The real compact translates already separate. Indeed a regular matrix coefficient zero on the dense real compact subgroup vanishes identically. Apply conjugation of compact sections first to $`D`$ and then to $`D^{-1}`$. Fullness of both evaluations gives equality of the spaces of functions used in the lemma on conjugate evaluations. That lemma gives $`S`$. $`\square`$
