---
id: harish_chandra.lift_parabolic_family
title: All chamber splittings after adjoining a fixed central summand
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.central_lift
- harish_chandra.central_change
- harish_chandra.graded_semisimple
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.LiftParabolicFamily
  declarations:
  - Langlands.HarishChandra.Parabolic.lift_parabolic_family
---

# All chamber splittings after adjoining a fixed central summand

**Theorem.** Assume compatible split central projections $`r,s`$
with sections $`j,n`$ on two ambient and Levi pairs, so that
$`re_1=es`$ and $`e_1n=je`$. Suppose there exists an opposite
pair with Levi $`e_1`$. Let $`(A_i)`$ be any family of parabolic
splittings over $`e`$ in which every member has an opposite.
There are splittings $`B_i`$ on subalgebras of $`\mathfrak g_1`$
and parabolic projections $`B_i\to A_i`$ over $`r,s`$. For every
$`i`$ and every $`b`$ in the larger Levi, if $`A_i`$ is graded by
$`sb`$, then $`B_i`$ is graded by $`b`$.

**Proof.** Each member of $`\ker r`$ centralizes the grading of
the given opposite pair. The centralizer of that grading equals
the larger Levi. The lifting theorem thus applies to the grading
of each $`A_i`$ given by any choice of opposite. Apply independence
of the lifted grading to obtain the assertion for every $`b`$.
$`\square`$
