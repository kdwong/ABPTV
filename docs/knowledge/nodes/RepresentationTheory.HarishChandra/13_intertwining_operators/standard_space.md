---
id: unitary_shimura.standard_space
title: Factorization in the full space of inducing parameters
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.generic_normalization
- unitary_shimura.adjacent_stages
- harish_chandra.generic_region
- unitary_shimura.parabolic_blocks
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.StandardSpace
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.standard_space
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Factorization in the full space of inducing parameters

Consider a family of inductions on an affine parameter space.
Take the parabolic, compact and ordinary eigenform hypotheses
of the factorization theorem on a grading line. Suppose a
single direction is a grading direction for the initial chamber,
and each inner character in the adjacent inductions depends
on a coordinate taking value one on this direction. Then
there is one rational cocycle of intertwining operators in
all variables, regular at the specified point on all increasing
intervals, with nonzero values satisfying every increasing
factorization. Each value spans the space of regular
specializations along the given direction.

**Proof.** Evaluation gives admissibility. Generic simplicity
holds on every translate of the given direction in every
chamber. Pullback of the inner operators and induction in stages
give the adjacent specializations with injective transpose.
Apply simultaneous normalization and use induction on the
number of intervals. $`\square`$
