---
id: harish_chandra.graded_comparison
title: The normalized action for two presentations of a graded parabolic
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.graded_graph
- harish_chandra.half_trace_change
- harish_chandra.is_compact_family
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedComparison
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.IsGradedBy.equiv
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.change_grading
---

# The normalized action for two presentations of a graded parabolic

**Theorem.** Let two parabolic splittings $`A,B`$ over the same
Levi embedding be graded by the same element $`a`$. There is a
unique Lie isomorphism $`\phi`$ from the parabolic of $`A`$ to that
of $`B`$ intertwining the inclusions and the projections. One has

$$
\frac12\mathrm{tr}_{\ker r_B}(\mathrm{ad}\phi X)
=\frac12\mathrm{tr}_{\ker r_A}(\mathrm{ad}X).
$$

Every compact realization of the normalized family for $`A`$ is
therefore a compact realization for $`B`$, with the same actions
and evaluation.

**Proof.** The graded graphs are equal. For every $`X`$ there is
a unique $`Y`$ with $`j_B Y=j_A X`$ and $`r_B Y=r_A X`$. These
identities determine a Lie homomorphism by injectivity of $`j_B`$.
Interchanging the splittings gives its inverse. The resulting
isomorphism identifies the projection kernels and conjugates
the actions on them. Invariance of trace proves the formula.
Consequently the two normalized evaluation laws coincide,
and the other compact realization conditions are unchanged.
$`\square`$
