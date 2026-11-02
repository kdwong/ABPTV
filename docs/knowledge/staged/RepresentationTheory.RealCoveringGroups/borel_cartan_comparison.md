---
id: unitary_shimura.borel_cartan_comparison
title: Borel subgroups, Cartan subgroups, and positive Lie roots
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
    locator: Section 1, p. 701; Definition 4.1, pp. 709-710; equation (4.3), p. 710
generality:
  reviewed: true
  prompt: Is this an explicit existence or comparison assertion, rather than a consequence supplied by a conditional definition?
  verdict: The full stated scope remains a theorem goal without a Lean witness.
verification: {}
---

# Borel subgroups, Cartan subgroups, and positive Lie roots

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Section 1, p. 701; [Definition 4.1](https://doi.org/10.1090/S0894-0347-06-00530-3), pp. 709-710; equation (4.3), p. 710. The paper uses the intersections of the Borel subgroup and its Cartan transform and the resulting split-root decomposition. This entry states the structural comparisons implicit in that setup; it is not a separately numbered theorem of ABPTV.

Use the algebraic group, actual real points, Cartan involution $\theta$, and real Borel subgroup $\mathbf B$ of [[node:unitary_shimura.notation|the notation definition]]. Put $K=G^\theta$, $A=B\cap\theta(B)$, and $M=A\cap K$, where $B$ is the actual point-image subgroup of $\mathbf B$.

**Theorem goal.** The subgroups $K$, $A$, and $B$ admit the compatible embedded Lie-subgroup structures required by that definition. The group $K$ is maximal compact. The subgroup $A$ is the full real-point group of a split geometrically maximal torus. The image $\mathfrak h$ of the actual differential of $A\hookrightarrow G$ is a Cartan subalgebra of $\mathfrak g_0=\operatorname{Lie}(G)$, and its adjoint action is triangularizable over $\mathbb R$. If $\mathfrak b$ is the corresponding differential image for $B$, then
$$
\Delta^+=\{\alpha\in\Delta:\mathfrak g_\alpha\subseteq\mathfrak b\}
$$
is a positive system in the canonical Lie root system $\Delta$.

The unipotent radical of $\mathbf B$ exists, and its real-point image is the subgroup $N$ used in the notation definition. Comparison of Lie roots with algebraic torus characters must use these actual inclusions.

This statement has no completed Lean proof. Conditional definitions of these objects do not prove the assertions of this theorem.

For a smooth central double cover, its inverse image of $K$ has the
compatible compact Lie-group structure used by the module definitions.
