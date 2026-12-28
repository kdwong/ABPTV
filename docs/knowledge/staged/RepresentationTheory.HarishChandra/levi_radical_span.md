---
id: harish_chandra.levi_radical_span
title: Descent of the two radical decompositions to the Levi
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.radical_projection
- harish_chandra.graded_semisimple
- harish_chandra.jacquet_roots
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.LeviRadicalSpan
  declarations:
  - Langlands.HarishChandra.Parabolic.Opposite.levi_radical_span
---

# Descent of the two radical decompositions to the Levi

**Lemma.** Suppose $`\mathfrak p,\bar{\mathfrak p}`$ are opposite
with grading $`a`$ and Levi $`\mathfrak l`$. Let $`Z_y`$ be a family
in $`\mathfrak l`$ containing $`a`$. Let $`N,M`$ be subsets of the
Levi algebra. Suppose the two ambient radicals, $`N`$, $`M`$,
and the joint centralizer of the $`Z_y`$ span $`\mathfrak g`$.
Then the spans of $`N,M`$ and the joint centralizer in $`\mathfrak l`$
span $`\mathfrak l`$.

**Proof.** The joint centralizer is contained in the centralizer
of the grading, which is the Levi. Its preimage in the Levi
centralizes the specified family by injectivity of the inclusion.
Apply the linear projection along the two radicals. $`\square`$
