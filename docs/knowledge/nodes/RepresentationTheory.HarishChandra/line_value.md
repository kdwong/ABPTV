---
id: harish_chandra.line_value
title: The specialization line in a space of morphisms
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_minors
- harish_chandra.spectral_line
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.LineValue
  declarations:
  - Langlands.HarishChandra.complement_infinite
  - Langlands.HarishChandra.IsRegularSpecialization.restrict
  - Langlands.HarishChandra.IsLineSpecialization
  - Langlands.HarishChandra.IsLineSpecialization.smul
  - Langlands.HarishChandra.IsLineSpecialization.proportional
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The specialization line in a space of morphisms

Fix a complex spectral line and a parameter $`x`$. A morphism at $`x`$
is a line specialization if it is a regular specialization of a
family of intertwining maps on the complement of a countable set.

**Proposition.** Regular specialization persists under restriction of
the parameter set. Suppose both families are irreducible outside
countable subsets, and the compact source is rational and admissible
for a reductive compact group. Then the line specializations are
either all zero or exactly the scalar multiples of any one nonzero
specialization.

**Proof.** The same fractions suffice on restriction. Remove both
exceptional sets and the exceptions for the two families of
intertwiners. The complement is infinite by uncountability of
$`\mathbb C`$, hence determines polynomials. Apply the result on
two by two minors. Scalar multiples are obtained by constant
rescaling. $`\square`$
