---
id: harish_chandra.radical_adjoint
title: The compact Levi action on the opposite radical
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_direction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RadicalAdjoint
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.radical_adjoint
  - Langlands.HarishChandra.Parabolic.Splitting.radical_derivation
  - Langlands.HarishChandra.Parabolic.Opposite.radical_trace
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The compact Levi action on the opposite radical

Let $`B`$ denote a parabolic splitting, $`\mathfrak u`$ the kernel
of its projection, and $`j_-`$ the inclusion in $`\mathfrak g`$.

**Lemma.** For each $`h`$ in the compact Levi there exists a
surjective linear map $`\alpha`$ on $`\mathfrak u`$ satisfying
$`j_-\alpha=\mathrm{Ad}(h)j_-`$. For $`Y`$ in the Levi the
endomorphism $`y=\mathrm{ad}(Y)|_{\mathfrak u}`$ is a derivation
and $`j_-yX=[Y,j_-X]`$. For the negative radical of a pair of
opposite splittings $`\mathrm{tr}(\mathrm{ad}_{\mathfrak u}X)=0`$
for all $`X\in\mathfrak u`$.

**Proof.** Compact stability of the parabolic and compatibility
with projection give existence of the first map. Injectivity of
$`j_-`$ gives linearity, and the action of $`h^{-1}`$ gives its
inverse. The infinitesimal identity follows from the embedding,
and Jacobi gives the derivation property. For the trace assertion
the half trace vanishes on each nonzero grading space because
it is a character. These spaces span the radical. Its adjoint
trace is twice the restriction of the half trace. $`\square`$
