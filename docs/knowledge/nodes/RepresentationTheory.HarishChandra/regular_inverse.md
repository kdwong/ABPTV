---
id: harish_chandra.regular_inverse
title: When a reverse factor specializes
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.rational_transition
- harish_chandra.operator_value
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.RegularInverse
  declarations:
  - Langlands.HarishChandra.HasOperatorValue.congr
  - Langlands.HarishChandra.HasOperatorValue.inverse_iff
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# When a reverse factor specializes

Suppose compact intertwiners $`A_z,B_z`$ are inverse to each
other on a subset of a complex vector space. Suppose
$`A_z`$ has regular value $`T`$ at $`x`$ in the Zariski closure
of this set.
Assume rational compact modules with finite multiplicities.
Then $`B_z`$ admits a regular operator value at $`x`$ if and
only if $`T`$ is an isomorphism.

**Proof.** If both values exist the two product identities
specialize, so the values are inverse. Conversely solve
$`A_zv=w`$ by the theorem on transitions, using the constant
identity family for the numerator. $`\square`$
