---
id: reductive_groups.unipotent_radical_definition
title: Unipotent algebraic groups and the unipotent radical
kind: definition
status: formalized
primary_topic: AlgebraicGroups.ReductiveGroups
topics:
- AlgebraicGroups.ReductiveGroups
uses:
- affine_group_schemes.comodule_definition
- affine_group_schemes.closed_normal_subgroups
- reductive_groups.geometric_borel_definition
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 1, p. 701, and Definition 4.1, pp. 709-710
  - artifact: milne-algebraic-groups-2022
    locator: Sections 6.45-6.46, p. 135, and Chapter 14(b), p. 280
generality:
  reviewed: true
  prompt: Are unipotence and greatestness stated for the actual algebraic group and its subgroup schemes?
  verdict: Rational representations use the original coordinate Hopf algebra; the radical condition retains closedness, smoothness, geometric connectedness, and normality on all test schemes. No existence theorem is asserted.
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ReductiveGroups.UnipotentRadical
  declarations:
  - Langlands.ReductiveGroups.IsUnipotentAlgebraicGroup
  - Langlands.ReductiveGroups.IsSmoothConnectedUnipotentSubgroup
  - Langlands.ReductiveGroups.IsUnipotentRadical
  - Langlands.ReductiveGroups.IsUnipotentRadical.isSmoothConnectedUnipotentSubgroup
  - Langlands.ReductiveGroups.IsUnipotentRadical.isNormal
  - Langlands.ReductiveGroups.IsUnipotentRadical.le_of_candidate
  - Langlands.ReductiveGroups.IsUnipotentRadical.unique
---

# Unipotent algebraic groups and the unipotent radical

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Section 1, p. 701, and [Definition 4.1](https://doi.org/10.1090/S0894-0347-06-00530-3), pp. 709-710. This is standard algebraic background for the unipotent radical of the chosen Borel subgroup used in these passages. ABPTV does not supply the general definition or proof given here; the original textbook sources below remain the primary references for that general statement.

Let $k$ be a field and let $\mathbf H$ be an affine algebraic group over $k$.
A rational representation of $\mathbf H$ is a right comodule over its
coordinate Hopf algebra $k[\mathbf H]$. A vector $v$ in such a comodule
with coaction $\rho$ is fixed if $\rho(v)=v\otimes 1$.

**Definition.** The group $\mathbf H$ is **unipotent** if every nonzero
finite-dimensional rational representation has a nonzero fixed vector.

**Definition.** A closed subgroup scheme $\mathbf U\subseteq\mathbf H$
satisfies the **unipotent-radical condition** if it is smooth,
geometrically connected, normal, and unipotent, and every closed subgroup scheme
with these four properties is contained in $\mathbf U$.

**Proposition.** A subgroup satisfying the unipotent-radical condition is
unique. Every smooth geometrically connected closed normal unipotent
subgroup is contained in it.

**Proof.** The inclusion is the defining greatestness condition. If two
subgroups satisfy that condition, each is contained in the other.
Antisymmetry of the subobject order gives equality. $\square$

Over $\mathbb R$ this is the usual smooth connected unipotent radical.
Its existence and its compatibility with extension of the ground field
are separate theorems.
