---
id: unitary_shimura.real_points_lie_structure
title: Real-point Lie structures and the tangent comparison
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.notation
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 1, pp. 701-702; Definition 4.1 and the notation preceding (4.3),
      pp. 709-710
generality:
  reviewed: true
  prompt: Is this an explicit existence or comparison assertion, rather than a consequence supplied by a conditional definition?
  verdict: The full stated scope remains a theorem goal without a Lean witness.
verification: {}
---

# Real-point Lie structures and the tangent comparison

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Section 1, pp. 701-702; [Definition 4.1](https://doi.org/10.1090/S0894-0347-06-00530-3) and the notation preceding (4.3), pp. 709-710. The paper uses the standard Lie structure on real points and the corresponding Lie algebras. This entry states the algebraic-to-analytic comparisons needed to justify that background; it is not a separately numbered theorem of ABPTV.

Let $\mathbf G$ satisfy the split simply connected almost-simple real algebraic group condition of [[node:unitary_shimura.notation|the notation definition]], and equip $G=\mathbf G(\mathbb R)$ with its regular-function topology.

**Theorem goal.** This same point group admits a compatible finite-dimensional real Lie-group structure. Its tangent Lie algebra is naturally isomorphic to the real Lie algebra of $\mathbf G$. Its Killing form is nondegenerate, and the group $G$ is connected.

Compatibility requires the given topology and group law, and smoothness of maps on real points induced by algebraic group homomorphisms. No different point group may be substituted for $G$.

This statement has no completed Lean proof. In particular, the topology and the Lie-group structure are distinct obligations.
