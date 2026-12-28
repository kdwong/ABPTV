---
id: unitary_shimura.reductive_weyl_factorization
title: The Langlands quotient and Weyl products with arbitrary split central character
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.central_unitary_restriction
- unitary_shimura.tempered_standard_system
- harish_chandra.central_parabolic_system
- unitary_shimura.induced_weyl_product
- harish_chandra.harish_chandra_equiv
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.ReductiveWeylFactorization
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.reductive_weyl_factorization
---

# The Langlands quotient and Weyl products with arbitrary split central character

**Theorem.** Let the parabolics of Theorem 70.2 of the standard module notes be obtained by adjoining a common split central summand to a family satisfying its geometric hypotheses. Let $`E`$ be an irreducible unitarizable Harish-Chandra module for the enlarged Levi satisfying the ordinary tempered exponent inequalities on the restricted root directions. Suppose that $`\nu`$ is a compatible character with the prescribed strictly positive real part on those directions. Then the enlarged normalized algebraic inductions are Harish-Chandra modules. They admit a coherent system of nonzero increasing operators satisfying the exact product formula along every length-additive factorization with admissible partial products. The long operator spans its intertwining space, has kernel the radical of its source and image the simple socle of its target. The image is the universal irreducible quotient. There is no sign condition on the additional central component of $`\nu`$.

**Proof.** Restrict $`E`$ to the real section and use the central restriction proposition. The ordinary exponent condition is precisely that of the restriction. Apply the tempered standard system theorem on this section and extend the resulting family by the central parabolic system theorem. Transport it by the canonical evaluation isomorphisms to the normalized algebraic inductions. The Weyl products, the irreducible quotient, the one-dimensional intertwining space and the Harish-Chandra conditions are preserved by these isomorphisms. $`\square`$
