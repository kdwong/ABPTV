---
id: unitary_shimura.rank_one_step
title: The adjacent operator from induction in stages
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.grading_line
- harish_chandra.line_pullback
- harish_chandra.parallel_lines
- unitary_shimura.rank_one_specialization
- harish_chandra.pair_category
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.RankOneStep
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.rank_one_step
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The adjacent operator from induction in stages

Let two compact realizations over a parameter space $`\Omega`$
be obtained by induction through the same outer parabolic with
opposite inner parabolics. Let the inner families depend on
one coordinate $`\ell`$ taking value $`1`$ on a direction $`u`$. Assume that the inner line has the direction
of a grading, the inducing module is irreducible and admissible,
and the inner source is finitely generated at $`\ell(o)`$. Take the
strict chamber inequalities, the inner filtration of the
kernel of evaluation and the outer filtration for the inductions
of the proper inner quotients as in the theorem on rank one
specialization. Assume finite multiplicities on the outer target.
Then there is a regular specialization of the outer intertwining
operators at $`o`$ on a set generic along $`u`$. Its transpose
is injective on the indicated eigenforms.

**Proof.** Construct a nonzero inner specialization by the
opposite parabolic theorem and pull it back along $`\ell`$.
The quotient of the inner target
by its image is proper. Use its quotient projection for the
outer filtration and apply the theorem on rank one specialization.
The zero quotient is included. $`\square`$
