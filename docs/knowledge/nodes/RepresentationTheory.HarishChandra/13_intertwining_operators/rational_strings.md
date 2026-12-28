---
id: unitary_shimura.rational_strings
title: Arbitrary strings and their regular values
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.rational_cocycle
- harish_chandra.regular_inverse
- unitary_shimura.parabolic_strings
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RationalStrings
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.rational_string
  - Langlands.RealCoveringGroups.StandardIntegral.value_string
  - Langlands.RealCoveringGroups.StandardIntegral.reverse_value
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Arbitrary strings and their regular values

A rational cocycle on parabolic inductions satisfies the
factorization identity on its common domain along every
string of parabolics with the given Levi, without a length
condition. If every individual factor has a regular operator
value at $`x`$, then so does the operator between the two
ends and its value is the product of the given values.
Assume the compact actions rational and of finite
multiplicities. If $`x`$ lies in the Zariski closure
of the common domain,
the reverse of a regular step has a regular value exactly
when the specified step has an invertible value.

**Proof.** Induct on the number of intervals using the cocycle
identity. For the second assertion use compatibility of regular
values with composition at each step. For the last assertion
apply the criterion for specialization of inverse families
to the two-step strings returning to their starting point.
$`\square`$
