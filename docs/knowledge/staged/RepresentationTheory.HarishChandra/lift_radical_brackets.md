---
id: harish_chandra.lift_radical_brackets
title: Lifting the grading brackets through a central projection
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.parabolic_projection
- harish_chandra.parabolic_splitting
- harish_chandra.central_splitting
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.LiftRadicalBrackets
  declarations:
  - Langlands.HarishChandra.Parabolic.Opposite.bracket_onto
  - Langlands.HarishChandra.Parabolic.ParabolicProjection.bracket_onto
---

# Lifting the grading brackets through a central projection

**Lemma.** Let $`A`$ belong to a pair of parabolics opposite for the grading $`a`$. The map $`\mathrm{ad}(t_Aa)`$ is surjective on the radical, where $`t_A`$ is the Levi section. Let $`B`$ be the corresponding parabolic in an enlargement, with isomorphic radical under the projection, and let the Levi and ambient sections $`j_M,j_G`$ satisfy $`e_1j_M=j_Ge`$. Then the map $`\mathrm{ad}(t_Bj_M a)`$ is surjective on the enlarged radical.

**Proof.** Each positive grading vector of degree $`c`$ belongs to the image since it is the bracket of $`t_Aa`$ with its multiple by $`c^{-1}`$. Such vectors span the radical. The projection of $`t_B j_M a`$ is $`t_A a`$ by compatibility of the inclusions and injectivity of the parabolic embedding. Since projection identifies the two radicals, the first surjectivity statement implies the second. $`\square`$
