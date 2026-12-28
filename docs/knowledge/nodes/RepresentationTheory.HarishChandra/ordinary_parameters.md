---
id: harish_chandra.ordinary_parameters
title: Ordinary parameters on a finite subspace
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_at_point
- harish_chandra.operator_value
- harish_chandra.spectral_line
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.OrdinaryParameters
  declarations:
  - Langlands.HarishChandra.HasRegularValue.finite_vanishing
  - Langlands.HarishChandra.HasOperatorValue.ordinary_parameters
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Ordinary parameters on a finite subspace

On the complex line a function with nonzero regular value
has at most finitely many zeros on the given subset. Consider
a family of compact morphisms with an operator value, rational
compact source and target of finite multiplicities. For a
fixed finite-dimensional subspace of the source, there is one
denominator nonzero at the point of specialization such that,
wherever it is nonzero on the given set, all the coefficients
on that subspace are regular with their actual values. This
second assertion holds in any number of variables.

**Proof.** Use a nonzero numerator for the first assertion.
For the second take a basis of the subspace. The images of
each basis vector lie in a fixed finite-dimensional space.
Discard the zeros of the finitely many denominators needed
for its coordinates. All other coefficients on the given
subspace are constant linear combinations of these. $`\square`$
