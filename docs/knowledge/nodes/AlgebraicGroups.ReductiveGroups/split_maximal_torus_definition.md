---
id: reductive_groups.split_maximal_torus_definition
title: Geometrically maximal tori and split maximal tori
kind: definition
status: formalized
primary_topic: AlgebraicGroups.ReductiveGroups
topics:
- AlgebraicGroups.ReductiveGroups
uses:
- tori.split_torus_scheme
- affine_group_schemes.closed_normal_subgroups
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 1, p. 701, and Definition 4.1, pp. 709-710
  - artifact: conrad-reductive-group-schemes
    locator: Sections 3.2 and 5.1; geometric maximality and split maximal tori over
      a field
generality:
  reviewed: true
  prompt: Does maximality range over all geometric tori rather than only ground-field
    split tori?
  verdict: The given inclusion is extended to an algebraic closure, and maximality
    ranges over all closed split-torus subobjects over that algebraically closed field.
tags:
- maximal-tori
- split-groups
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ReductiveGroups.SplitMaximalTorus
  declarations:
  - Langlands.ReductiveGroups.IsSplitTorusSubgroup
  - Langlands.ReductiveGroups.IsGeometricMaximalTorus
  - Langlands.ReductiveGroups.HasSplitMaximalTorus
  - Langlands.ReductiveGroups.IsGeometricMaximalTorus.isTorusSplitBy
  - Langlands.ReductiveGroups.IsGeometricMaximalTorus.baseChange_eq_of_le
---

# Geometrically maximal tori and split maximal tori

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Section 1, p. 701, and [Definition 4.1](https://doi.org/10.1090/S0894-0347-06-00530-3), pp. 709-710. This is standard algebraic background for the split maximal torus and split Cartan subgroup used in these passages. ABPTV does not supply the general definition or proof given here; the original textbook sources below remain the primary references for that general statement.

Let $k$ be a field, let $K$ be a specified algebraic closure of $k$, and
let $G$ be a group scheme over $k$. Use the actual categorical base change
of group schemes and their subgroup inclusions.

**Definition.** A **torus subgroup** of a group scheme over $K$ is a
closed subgroup which is a
[[node:tori.split_torus_scheme|split torus]] over $K$.
A **maximal torus** over $K$ is a maximal element among these subgroups,
with respect to inclusion.

**Definition.** A closed subgroup $T\subseteq G$ is a
**geometrically maximal torus** if $T_K$ is a maximal torus of $G_K$.
It is a **split maximal torus** if, in addition, $T$ is split over $k$.
The property **having a split maximal torus** means that such a subgroup
$T$ exists.

Maximality in this definition is tested against all torus subgroups over
$K$. It is not maximality merely among split torus subgroups over $k$.
For the connected reductive groups occurring in ABPTV, existence of a
split maximal torus is the splitness condition over the ground field.
The reductive, almost-simple, and simply connected hypotheses remain
separate from the definition of a split maximal torus.

**Proposition.** A geometrically maximal torus is a torus split by the
specified algebraic closure. If $T_K\subseteq Q\subseteq G_K$ and $Q$ is
any closed torus subgroup over $K$, then $T_K=Q$.

**Proof.** Membership in the class of maximal torus subobjects includes
the split-torus condition on the actual base-changed subobject. Its
canonical representative is isomorphic to the pullback of $T$, giving
the first assertion by invariance under group-scheme isomorphisms.
The second assertion is maximality in the actual subobject order. The
subgroup $Q$ is not required to descend to $k$. $\square$
