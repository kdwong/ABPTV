---
id: unitary_shimura.connected_double_cover_existence
title: Existence and uniqueness of the connected double cover
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.notation
- unitary_shimura.real_points_lie_structure
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Definition 1.1 and its accompanying explanation, p. 702
generality:
  reviewed: true
  prompt: Is this an explicit existence or comparison assertion, rather than a consequence supplied by a conditional definition?
  verdict: The full stated scope remains a theorem goal without a Lean witness.
verification: {}
---

# Existence and uniqueness of the connected double cover

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Definition 1.1](https://doi.org/10.1090/S0894-0347-06-00530-3) and its accompanying explanation, p. 702. The paper asserts existence and uniqueness of the connected nontrivial two-fold cover there and refers to [St] and [A]. The assertion occurs within the setup, not as a separately numbered existence theorem.

Let $`\mathbf G`$ satisfy the split simply connected almost-simple real algebraic group condition, and let $`G=\mathbf G(\mathbb R)`$ have the compatible Lie-group structure of [[node:unitary_shimura.real_points_lie_structure|the real-point Lie-structure theorem]].

**Theorem goal.** There exists a connected smooth central double cover $`p:\widetilde G\to G`$. For any two such covers $`p_i:\widetilde G_i\to G`$, there exists a Lie-group isomorphism $`f:\widetilde G_1\to\widetilde G_2`$ satisfying $`p_2\circ f=p_1`$.

Here a connected smooth central double cover has exactly the meaning specified in [[node:unitary_shimura.notation|the notation definition]]: the original central kernel has two elements, the projection is a smooth covering homomorphism, and the total group is connected. The theorem asserts uniqueness up to isomorphism over $`G`$, not uniqueness of a chosen presentation.

This statement has no completed Lean proof. It does not follow from the definition of a central double cover.
