---
id: harish_chandra.reversing_parabolic
title: The Lie isomorphisms determined by reversal of a grading
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.graded_nilradical
- harish_chandra.graded_semisimple
- harish_chandra.reversing_compact_levi
- harish_chandra.conjugate_embeddings
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ReversingParabolic
  declarations:
  - Langlands.HarishChandra.Parabolic.Opposite.reversing_radical
  - Langlands.HarishChandra.Parabolic.Opposite.reversing_parabolic
---

# The Lie isomorphisms determined by reversal of a grading

**Proposition.** Let $`A,B`$ be opposite parabolics for a grading $`a`$. If $`\mathrm{Ad}(k)a=-a`$, then conjugation by $`k`$ carries the nilradical of $`A`$ onto that of $`B`$ and preserves the common Levi. It induces isomorphisms $`u:\mathfrak p_A\to\mathfrak p_B`$ and $`f:\mathfrak l\to\mathfrak l`$ such that $`r_Bu=fr_A`$.

**Proof.** Conjugation by $`k`$ carries every positive eigenspace for $`a`$ to the eigenspace of the same degree for $`-a`$. By the spectral description of the nilradicals this maps the first nilradical into the second. Apply the same argument to $`k^{-1}`$ for the reverse inclusion. Since the Levi is the centralizer of $`a`$, it is preserved as well. Decomposing each parabolic into its Levi and nilradical gives both the isomorphism of parabolics and the formula for the projections. $`\square`$
