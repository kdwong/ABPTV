---
id: unitary_shimura.long_from_involution
title: The universal Langlands quotient from a Cartan involution
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.standard_long_operator
- unitary_shimura.restricted_iwasawa_of_involution
- unitary_shimura.chamber_half_sum_exists
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.LongFromInvolution
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.long_from_involution
---

# The universal Langlands quotient from a Cartan involution

**Theorem.** Let $`P`$ and $`\bar P`$ be opposite parabolics with
common Levi and opposite grading elements $`a,-a`$. Work with two
Cartan refinements of these parabolics whose real split embeddings
are opposite. Assume the hypotheses of
[[node:unitary_shimura.restricted_iwasawa_of_involution|the theorem on the two minimal gradings]].
Assume the compact stabilizer of $`a`$ is the compact subgroup of
the Levi. Let $`\nu`$ be an invariant Lie character of the Levi,
zero on its compact Lie algebra and with real part on the real
split directions equal to the Killing pairing with $`a`$. Assume
the chosen split directions and generators of the minimal Levi
nilradical are real. Let $`E`$ be any irreducible unitarizable
Harish-Chandra module for the Levi, with the specified Zariski-dense
compact real subgroup, satisfying the ordinary tempered exponent
inequality for the trace half sum of that nilradical.

Write $`I=I_P(E,\nu)`$ and $`O=I_{\bar P}(E,\nu)`$ for the algebraic
normalized inductions. These are Harish-Chandra modules. Their
intertwining space from $`I`$ to $`O`$ has dimension one. Every nonzero
$`T:I\to O`$ has the greatest proper submodule of $`I`$ as kernel
and the irreducible socle of $`O`$ as image. It induces the unique
isomorphism of the head of $`I`$ with this socle compatible with $`T`$.
Both are Harish-Chandra modules. For any irreducible quotient
$`q:I\twoheadrightarrow V`$ there is a unique isomorphism
$`V\to\mathrm{im}T`$ whose composite with $`q`$ is $`T`$ with
codomain restricted to its image. There are no nonzero maps from a
proper submodule of $`I`$ to $`O`$, and every nonzero map from a
submodule of $`O`$ into $`O`$ is injective.

**Proof.** Construct the restricted Iwasawa coordinates from the
involution and the two gradings. Their nilradical spans are the given
ones. The projected half-sum theorem gives a unique weight with the
defining trace property, so the exponent inequality applies to it.
Apply the general long-operator theorem to these coordinates. $`\square`$
