---
id: harish_chandra.reversing_compact_levi
title: A grading reversal normalizes the compact Levi
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.parabolic_splitting
- harish_chandra.pair_embedding
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ReversingCompactLevi
  declarations:
  - Langlands.HarishChandra.Parabolic.reverses_inverse
  - Langlands.HarishChandra.Parabolic.Opposite.reversing_compact_levi
---

# A grading reversal normalizes the compact Levi

**Lemma.** Suppose that $`H`$ is the full stabilizer of the grading element $`a`$ in $`K`$. If $`k\in K`$ satisfies $`\mathrm{Ad}(k)a=-a`$, there is a group automorphism $`b`$ of $`H`$ with $`i(b(h))=ki(h)k^{-1}`$ for all $`h\in H`$, where $`i:H\hookrightarrow K`$ is the compact inclusion.

**Proof.** Both $`k`$ and $`k^{-1}`$ exchange the grading element and its negative. The stabilizers of the two elements agree, so conjugation by $`k`$ preserves the stabilizer and acts bijectively on it. Injectivity of $`i`$ gives the result. $`\square`$
