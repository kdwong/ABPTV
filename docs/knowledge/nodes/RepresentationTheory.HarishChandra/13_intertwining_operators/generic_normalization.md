---
id: unitary_shimura.generic_normalization
title: A simultaneous choice on every parabolic interval
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.chamber_normalization
- harish_chandra.regular_along
- harish_chandra.regular_cocycle
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Normalization.GenericNormalization
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.generic_normalization
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A simultaneous choice on every parabolic interval

Let a finite central arrangement have initial and opposite
chambers. Suppose there are rational admissible compact
families, generically simple in one direction. At each
increasing adjacent pair suppose a regular specialization in
that direction is given whose transpose is injective on the
specified ordinary eigenforms. Suppose this space of forms
is nonzero in the opposite chamber. There are simultaneous
nonzero specializations on all increasing intervals, unique
up to scalars on each interval, multiplying exactly on all
increasing triples and realized by a single rational cocycle.

**Proof.** Intersect the finitely many sets of simplicity and
of definition of the adjacent families. This intersection is
generic along the chosen direction, hence Zariski dense.
Apply the chamber normalization theorem on this intersection,
then the rational cocycle theorem with the initial chamber.
Proportionality holds for specializations with any domain
generic in this direction by intersection once more. $`\square`$
