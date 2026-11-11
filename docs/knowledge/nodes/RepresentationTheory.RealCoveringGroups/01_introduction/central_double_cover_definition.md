---
id: unitary_shimura.central_double_cover_definition
title: Topological and smooth central double covers
kind: definition
status: formalized
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.covering_subgroups
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Definition 1.1, p. 702; Definition 4.1, p. 709
generality:
  reviewed: true
  prompt: Does the definition retain Ma's central extension and the actual topology
    and smooth projection?
  verdict: The algebraic extension is unchanged. Topological and smooth covering conditions
    are added to its actual projection; subgroup restrictions retain the distinguished
    kernel element.
tags:
- central-double-covers
- lie-groups
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralDoubleCover
  declarations:
  - Langlands.RealCoveringGroups.preimageCover
  - Langlands.RealCoveringGroups.preimageCover_proj
  - Langlands.RealCoveringGroups.preimageCover_z
  - Langlands.RealCoveringGroups.preimageCover_isGenuine_iff
  - Langlands.RealCoveringGroups.IsTopologicalDoubleCover
  - Langlands.RealCoveringGroups.IsTopologicalDoubleCover.preimageCover
  - Langlands.RealCoveringGroups.IsLieGroupDoubleCover
  - Langlands.RealCoveringGroups.IsLieGroupDoubleCover.isTopologicalDoubleCover
---

# Topological and smooth central double covers

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Definition 1.1](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 702; [Definition 4.1](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 709. These passages specify the two-fold covering extension and allow the trivial covering in the general setting. The explicit topological and smooth conditions in this entry express that convention on the original groups.

Let $G$ and $\widetilde G$ be topological groups. Fix Ma's existing
algebraic central double cover $p:\widetilde G\to G$, with distinguished
central element $\epsilon\ne1$ and kernel $\{1,\epsilon\}$.

**Definition.** This extension is a **topological central double cover**
if its actual projection $p$ is a covering map. If $G$ and $\widetilde G$
are supplied finite-dimensional real Lie groups, it is a **smooth central
double cover** if, in addition, $p$ is smooth.

**Construction.** For a subgroup $H\subseteq G$, the restriction is the
algebraic central double cover
$$
p^{-1}(H)\longrightarrow H
$$
with the original projection restricted to this subgroup and distinguished
element $\epsilon$ regarded as an element of $p^{-1}(H)$.
If $p$ is a covering map, this restriction is a topological central double
cover for the subspace topologies.
For a representation $\rho$ of $p^{-1}(H)$, the existing genuine condition
for this restricted cover is exactly
$\rho(\epsilon)v=-v$ for every vector $v$, with the original kernel element
regarded as an element of the inverse-image subgroup.

**Proof.** Surjectivity and the kernel description are the corresponding
restriction results in
[[node:unitary_shimura.covering_subgroups|central covers over subgroups]].
Centrality and the order-two identity descend directly from their original
equations. The covering-map assertion is restriction to the inverse image
of $H$. $\square$
