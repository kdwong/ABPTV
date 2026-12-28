---
id: harish_chandra.regular_span
title: A subspace defined by linear systems at the origin
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.parameter_line
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.RegularSpan
  declarations:
  - Langlands.HarishChandra.regularSpan
  - Langlands.HarishChandra.regularSpan.mem
  - Langlands.HarishChandra.regularSpan.le
  - Langlands.HarishChandra.regularSpan.stable
  - Langlands.HarishChandra.regularSpan.sup_closed
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# A subspace defined by linear systems at the origin

**Definition.** For a complex vector space $`M`$, a linear endomorphism
$`T`$ and a subspace $`F`$, let $`\mathcal R_T(F)`$ consist of the
elements of the finite-dimensional subspaces $`W`$ satisfying
$`W\subseteq F+TW`$.

**Lemma.** This is a subspace containing $`F`$ and stable under $`T`$.

**Proof.** The given finite-dimensional subspaces are closed under
finite sums. A line through a vector of $`F`$ is one such subspace.
For stability enlarge $`W`$ to $`W+TW`$, which also satisfies the
containment. $`\square`$
