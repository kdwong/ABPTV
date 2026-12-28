---
id: unitary_shimura.reductive_long_operator
title: The long operator for opposite parabolics with split centre
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.standard_long_operator
- unitary_shimura.central_unitary_restriction
- harish_chandra.central_parabolic_part
- harish_chandra.central_induction_equiv
- harish_chandra.central_monoform
- harish_chandra.transport_vanishing
- harish_chandra.nonzero_contragredient
- harish_chandra.intrinsic_image
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.ReductiveLongOperator
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.reductive_long_operator
---

# The long operator for opposite parabolics with split centre

**Theorem.** Let $`P_1,\bar P_1`$ be opposite parabolics obtained by adjoining a common split central summand to the opposite parabolics in the standard long operator theorem. The section on the Levi preserves the real Lie algebra. Let $`E`$ be any irreducible unitarizable Harish-Chandra module for the enlarged Levi satisfying the ordinary tempered exponent criterion, and let $`\nu_1`$ be a compatible character having the required real part in the restricted root directions. Put $`I=I_{P_1}(E,\nu_1)`$ and $`O=I_{\bar P_1}(E,\nu_1)`$.

The two inductions, the head of $`I`$ and the socle of $`O`$ are Harish-Chandra modules. Every nonzero map from a submodule of $`O`$ to $`O`$ is injective. Every morphism to $`O`$ from a proper submodule of $`I`$ is zero. The intertwining space from $`I`$ to $`O`$ is one-dimensional and any nonzero element $`T`$ has greatest proper kernel, simple image equal to the socle, and identifies this socle with the head of $`I`$. For each simple quotient $`q:I\to L`$ the isomorphism $`L\to\mathrm{im}T`$ induced by $`T`$ is unique. No intermediate parabolics are required.

**Proof.** Restrict to the real section and write $`\chi`$ for the scalar contribution of $`E`$. Choose a linear extension of $`\chi+\nu_1`$ from the enlarged Levi to the enlarged ambient algebra and compose it with projection onto the central ideal. The resulting invariant character has the required restriction to both parabolics by the central projection formula. The two enlarged inductions are therefore the same common scalar twist of the two original inductions, with the identifications preserving evaluation. Apply the standard long operator theorem for the smaller pair. Vanishing, injectivity for nonzero maps on submodules of the target and existence of a nonzero opposite map pass to the larger pair by the two transport lemmas. The intrinsic image theorem now gives the assertions for every nonzero opposite map. $`\square`$
