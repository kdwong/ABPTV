---
id: reductive_groups.geometric_borel_definition
title: Geometric Borel subgroups
kind: definition
status: formalized
primary_topic: AlgebraicGroups.ReductiveGroups
topics:
- AlgebraicGroups.ReductiveGroups
uses:
- affine_group_schemes.closed_normal_subgroups
- reductive_groups.borel_subgroups
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 1, p. 701, and Definition 4.1, p. 709
  - artifact: conrad-reductive-group-schemes
    locator: Section 1.1, Definition 1.1.5, p. 8; smooth affine groups over an algebraically
      closed field
  - artifact: sga3
    locator: Expose XIV, Definitions 4.1 and 4.5
generality:
  reviewed: true
  prompt: Is maximality geometric, and is solvability tested only within its stated
    smooth algebraically closed scope?
  verdict: The algebraically closed definition retains closedness, smoothness, affineness,
    finite type, and connectedness. The geometric definition applies it to the actual
    base change to a specified algebraic closure.
tags:
- borel-subgroups
- geometric-subgroups
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ReductiveGroups.GeometricSubgroups
  declarations:
  - Langlands.ReductiveGroups.IsSmoothConnectedAlgebraicGroup
  - Langlands.ReductiveGroups.IsSmoothConnectedAlgebraicGroup.toIsAlgebraicGroup
  - Langlands.ReductiveGroups.IsSmoothConnectedAlgebraicSubgroup
  - Langlands.ReductiveGroups.IsSmoothConnectedSolvableSubgroup
  - Langlands.ReductiveGroups.IsBorelSubgroup
  - Langlands.ReductiveGroups.IsGeometricBorelSubgroup
---

# Geometric Borel subgroups

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Section 1, p. 701, and [Definition 4.1](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 709. This is standard algebraic background for the algebraic Borel subgroup defined over the split real field used in these passages. ABPTV does not supply the general definition or proof given here; the original textbook sources below remain the primary references for that general statement.

Let $`K`$ be an algebraically closed field. A **smooth connected algebraic
group** over $`K`$ means a group scheme whose structure morphism is smooth
and affine of finite type and whose underlying scheme is geometrically
connected. These conditions give the existing algebraic-group structure
on the same scheme with the same group law.

Let $`G`$ be such a smooth connected algebraic group.
A **smooth connected solvable algebraic subgroup** of $`G`$ is a closed
subgroup scheme $`H`$ whose structure morphism is smooth and affine of finite
type, whose underlying scheme is geometrically connected, and whose actual
group $`H(K)`$ is solvable. Here solvability has its ordinary group-theoretic
meaning: the derived series terminates at the trivial subgroup.
This is the convention of Conrad’s definition of solvability within the stated
smooth algebraic scope.

**Definition.** A subgroup scheme $`B\subseteq G`$ is a **Borel subgroup** if
it is maximal among smooth connected solvable algebraic subgroups of $`G`$.
Thus $`B`$ has these properties, and every subgroup $`H`$ with these properties
and $`B\subseteq H`$ satisfies $`H=B`$.

**Lemma.** If $`B`$ and $`B'`$ are Borel subgroups of $`G`$ and $`B\subseteq B'`$,
then $`B=B'`$.

**Proof.** The subgroup $`B'`$ is smooth, connected, and solvable. Maximality
of $`B`$ therefore gives the reverse inclusion $`B'\subseteq B`$, proving
the assertion. $`\square`$

Let $`k`$ be a field, let $`\overline{k}`$ be a specified algebraic closure,
and let $`B\subseteq G`$ be a subgroup scheme over $`k`$. Write

$$
G_{\overline{k}}=G\times_{\mathrm{Spec}\thinspace k}\mathrm{Spec}\overline{k},
\qquad
B_{\overline{k}}=B\times_{\mathrm{Spec}\thinspace k}\mathrm{Spec}\overline{k}.
$$

**Definition.** The subgroup $`B`$ is a **geometric Borel subgroup** if
$`B_{\overline{k}}`$ is a Borel subgroup of $`G_{\overline{k}}`$ in the preceding
sense. In particular, maximality is tested against all smooth connected
solvable algebraic subgroups of $`G_{\overline{k}}`$.

The base changes are the categorical pullbacks of the given group schemes
and the given inclusion. No independently supplied extension of the group
or the subgroup is substituted. No existence or conjugacy theorem is part
of these definitions.

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/AlgebraicGroups.ReductiveGroups/geometric_borel_definition.md) includes supplementary proofs for this entry.
