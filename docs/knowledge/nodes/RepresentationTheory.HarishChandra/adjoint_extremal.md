---
id: harish_chandra.adjoint_extremal
title: The determinant of the opposite nilradical
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.extremal_pair
- harish_chandra.tensor_power_exists
- harish_chandra.determinant_normalization
- harish_chandra.determinant_projection
- harish_chandra.determinant_trace
- harish_chandra.alternating_trace
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.AdjointExtremal
  declarations:
  - Langlands.HarishChandra.Jacquet.adjoint_extremal
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The determinant of the opposite nilradical

**Proposition.** Suppose $`p:\mathfrak g\to\mathbb C^n`$ maps
$`v_i`$ to the coordinate basis, and let $`S`$ be their span.
Let the grading $`a`$ preserve $`\ker p`$ and have each $`v_i`$ as
an eigenvector. Suppose every $`U\in N`$ is of nonzero degree
and preserves $`\ker p`$, every split direction $`H_i`$ preserves
$`\ker p`$ and has trace of strictly positive real part on
$`\mathfrak g/\ker p`$, and all $`X_j`$ preserve $`S`$. There exists
an extremal pair as in [[node:harish_chandra.extremal_pair]].

**Proof.** In the $`n`$th diagonal tensor power of the adjoint
module take the normalized alternating tensor on the $`v_i`$
and the determinant functional induced by $`p`$. Their pairing
is one by [[node:harish_chandra.determinant_normalization]].
The eigenvector identities for $`a`$ and the $`X_j`$ follow from
[[node:harish_chandra.alternating_trace]]. The quotient matrices
give the functional identities for $`a`$, $`N`$ and the $`H_i`$
by [[node:harish_chandra.determinant_trace]]. The two matrices
for $`a`$ agree and the diagonal for each $`U\in N`$ is zero
by [[node:harish_chandra.determinant_projection]]. $`\square`$
