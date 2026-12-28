---
id: unitary_shimura.adjacent_stages
title: Induction through the Levi of a wall
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.rank_one_step
- harish_chandra.is_compact_family
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.AdjacentStages
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.AdjacentStages
  - Langlands.RealCoveringGroups.StandardIntegral.AdjacentStages.operator
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Induction through the Levi of a wall

For two given ambient families suppose a realization by the
same outer parabolic of the two opposite inner inductions
exists. The inner parameter is $`\ell(z)`$ for a coordinate
whose value on the chosen direction is $`1`$, and the outer
parameter may involve every variable. Include finite generation of the inner source at the parameter,
the inner grading direction, and the two weight filtrations
in the hypotheses, as in the adjacent operator theorem. The
Levi and the two inner parabolics may vary from wall to wall.
The induced regular specialization is injective under pullback
on the specified ordinary eigenforms.

**Proof.** Use the adjacent operator theorem with the inner and
outer evaluations and the filtrations of the given stages.
$`\square`$
