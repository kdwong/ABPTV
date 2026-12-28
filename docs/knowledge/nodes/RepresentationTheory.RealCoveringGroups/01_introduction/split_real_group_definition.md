---
id: unitary_shimura.split_real_group_definition
title: The split simply connected almost-simple real algebraic group
kind: definition
status: formalized
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- reductive_groups.geometric_almost_simple_definition
- reductive_groups.central_isogeny_definition
- reductive_groups.split_maximal_torus_definition
- affine_group_schemes.real_points_topology
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Opening paragraph of Section 1, p. 701, and Definition 1.1, p. 702
generality:
  reviewed: true
  prompt: Are splitness, geometric almost-simplicity, and algebraic simple connectedness
    imposed on one actual real algebraic group scheme?
  verdict: The conjunction uses the given scheme and its given group law throughout.
    The extension to the complex field is the actual categorical base change, and
    no analytic Lie-group structure is asserted by this algebraic definition.
tags:
- split-real-groups
- abptv
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitRealGroup
  declarations:
  - Langlands.RealCoveringGroups.IsSplitSimplyConnectedAlmostSimpleRealGroup
  - Langlands.RealCoveringGroups.IsSplitSimplyConnectedAlmostSimpleRealGroup.isGeometricallyAlmostSimple
  - Langlands.RealCoveringGroups.IsSplitSimplyConnectedAlmostSimpleRealGroup.isAlgebraicallySimplyConnected
  - Langlands.RealCoveringGroups.IsSplitSimplyConnectedAlmostSimpleRealGroup.hasSplitMaximalTorus
---

# The split simply connected almost-simple real algebraic group

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Opening paragraph of Section 1, p. 701, and [Definition 1.1](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 702. These passages specify the split real form of a simple simply connected algebraic group. This entry makes the algebraic conditions explicit on the original real group scheme; it does not assert the existence of its compatible analytic structure.

Let $`\mathbf G`$ be a smooth geometrically connected affine algebraic
group over $`\mathbb R`$.

**Definition.** The group $`\mathbf G`$ satisfies the **split simply
connected almost-simple real algebraic group condition** if:

1. Its actual complexification $`\mathbf G_{\mathbb C}`$ is
   [[node:reductive_groups.geometric_almost_simple_definition|almost simple]].
2. It is [[node:reductive_groups.central_isogeny_definition|algebraically simply connected]].
3. It has a [[node:reductive_groups.split_maximal_torus_definition|split geometrically maximal torus]]
   over $`\mathbb R`$, with maximality tested after the actual extension
   $`\mathbb R\subseteq\mathbb C`$.

These are the algebraic group assumptions used in the ABPTV notation.
The simplicity convention permits a finite center. Algebraic simple
connectedness is the central-isogeny condition, independent of topological
simple connectedness.

The real group has the existing point carrier $`G=\mathbf G(\mathbb R)`$
and the existing
[[node:affine_group_schemes.real_points_topology|regular-function topology]].
Construction of its compatible smooth manifold and Lie-group structure
is a separate theorem, rather than an additional group substituted for
this point carrier.
