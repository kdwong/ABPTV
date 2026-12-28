---
id: harish_chandra.central_induction_equiv
title: The central twist of a single normalized algebraic induction
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.canonical_compact_family
- harish_chandra.central_family
- harish_chandra.compact_values
- harish_chandra.is_compact_family
- harish_chandra.central_generation
- harish_chandra.harish_chandra_equiv
- harish_chandra.parabolic_characters
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.CentralInductionEquiv
  declarations:
  - Langlands.HarishChandra.Parabolic.ParabolicProjection.induction_equiv
---

# The central twist of a single normalized algebraic induction

**Proposition.** Let a parabolic projection $`p_1\to p`$ be compatible with a projection $`r`$ of ambient pairs and a projection $`m`$ of Levi algebras. The compact groups and the inclusion of the compact Levi agree. Let the two inducing actions and parameters satisfy $`d_1=dm+\chi\thinspace1`$ and $`\nu,\nu_1`$, respectively. Suppose that a compact invariant ambient Lie character $`c`$, zero on the compact Lie algebra, restricts to $`(\chi+\nu_1-\nu m)`$ pulled back from the enlarged Levi. If $`I`$ is the normalized algebraic induction on the smaller pair, the enlarged induction is isomorphic to $`I`$ with differential pulled back along $`r`$ and shifted by $`c`$. The isomorphism preserves evaluation at the identity and the Harish-Chandra property passes to the enlarged induction.

**Proof.** Regard the original induction as its own compact realization by the evaluation, separation and extension theorems. Pullback and the given character equation preserve the normalized parabolic condition since the radical traces agree. The compact evaluations still separate points and realize all compact sections. The compact realization theorem gives the required isomorphism. Both finiteness conditions are unchanged by a common scalar twist along a surjection. $`\square`$
