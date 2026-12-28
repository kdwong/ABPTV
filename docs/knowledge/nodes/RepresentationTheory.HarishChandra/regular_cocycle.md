---
id: harish_chandra.regular_cocycle
title: The common rational family in several variables
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.dense_open
- harish_chandra.simultaneous_open
- harish_chandra.rational_cocycle
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Normalization.RegularCocycle
  declarations:
  - Langlands.HarishChandra.IsRegularSpecialization.rational_cocycle
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The common rational family in several variables

Suppose that the hypotheses of simultaneous specialization
hold on a set generic along a fixed direction, with polynomial
coefficient algebra. Assume rational admissible compact actions.
If there is an initial index $`p`$ with all pairs from $`p`$ prescribed,
and the specializations $`T_{ji}`$ satisfy $`T_{jp}=T_{ji}T_{ip}`$,
then a single rational cocycle on a Zariski dense subset of the
parameter space has the specified values at $`x`$.

**Proof.** Pass to a common domain of isomorphisms by deleting
one hypersurface. The remaining set is Zariski dense. Apply
the simultaneous normalization theorem there. $`\square`$
