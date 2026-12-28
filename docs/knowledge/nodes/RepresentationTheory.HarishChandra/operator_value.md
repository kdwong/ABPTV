---
id: harish_chandra.operator_value
title: Specialization of a specified family of compact intertwiners
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_specialization
- harish_chandra.regular_vectors
- harish_chandra.finite_multiplicity
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.OperatorValue
  declarations:
  - Langlands.HarishChandra.HasOperatorValue
  - Langlands.HarishChandra.HasOperatorValue.restrict
  - Langlands.HarishChandra.HasOperatorValue.unique
  - Langlands.HarishChandra.HasOperatorValue.comp
  - Langlands.HarishChandra.HasOperatorValue.identity
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Specialization of a specified family of compact intertwiners

Fix a family $`A(z)`$ of compact intertwiners. Say it has
operator value $`T`$ at $`x`$ on $`S`$ when every matrix coefficient
has regular value there equal to that of $`T`$. Restricting $`S`$
preserves this condition. If $`x`$ belongs to the Zariski closure
of $`S`$, this value is unique. Under rationality of the compact
source and finite multiplicities of the intermediate compact
space, composition of such families has as its value the
composition of the two given values. The constant identity
family has the identity as its value.

**Proof.** Scalar uniqueness applies to each coefficient.
The images of a fixed vector under compact intertwiners lie
in one finite-dimensional space by finite multiplicities.
The entries of a composite are therefore finite sums of
products of regular coefficients. $`\square`$
