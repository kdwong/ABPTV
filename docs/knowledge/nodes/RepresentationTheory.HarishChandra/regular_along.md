---
id: harish_chandra.regular_along
title: Regular values on a generic set in the parameter space
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.generic_along
- harish_chandra.regular_minors
- harish_chandra.line_value
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularAlong
  declarations:
  - Langlands.HarishChandra.IsRegularAlong
  - Langlands.HarishChandra.IsRegularAlong.proportional
  - Langlands.HarishChandra.regular_along_one
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Regular values on a generic set in the parameter space

Say that a map is a regular specialization along $`u`$ if it
is the value at $`x`$ of a family on some set generic along $`u`$,
with coefficients regular in all variables at $`x`$.
Suppose both modules are generically simple along $`u`$ and
the source is rational and admissible for the compact group.
Then all such specializations are scalar multiples of any
nonzero one. For a single parameter and $`u=1`$ the definition
agrees with regular specialization on the line.

**Proof.** Intersect the two parameter sets and the two
simplicity sets. The resulting set is Zariski dense, so
the theorem on minors applies. In one variable the condition
on the exceptional set is equivalent to countability, since
translation by a fixed complex number is bijective. $`\square`$
