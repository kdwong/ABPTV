---
id: harish_chandra.rational_cocycle
title: Rational normalization for all pairs of chambers
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.simultaneous_parameters
- harish_chandra.operator_cancellation
- harish_chandra.rational_transition
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Normalization.RationalCocycle
  declarations:
  - Langlands.HarishChandra.IsRationalCocycle
  - Langlands.HarishChandra.IsRationalCocycle.of_simultaneous
  - Langlands.HarishChandra.IsLineSpecialization.rational_cocycle
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Rational normalization for all pairs of chambers

Let a finite collection of generically simple families have
rational compact spaces with finite multiplicities. Suppose
a coherent nonzero line specialization is prescribed on
each increasing interval, with an initial chamber $`p`$ below
all chambers. There is a common complement of a countable
set and a rational cocycle on all ordered pairs there.
It specializes to every prescribed map on increasing intervals.
In several variables the same conclusion holds on any common
set of simple parameters on which the representatives are
isomorphisms and whose Zariski closure contains the point
of specialization.

**Proof.** Choose representatives $`F_i`$ for the maps out of
$`p`$, invertible on a common generic set. Define
$`A_{ji}(z)=F_j(z)F_i(z)^{-1}`$. The identity and cocycle laws
follow by cancellation and rationality follows from the
transition theorem. For each increasing pair choose any family
realizing the prescribed value on the same common set. Its
composition with $`F_i`$ specializes to the nonzero prescribed
value of $`F_j`$. Cancellation through this nonzero specialized
composite proves that $`A_{ji}`$ has the desired value. $`\square`$
