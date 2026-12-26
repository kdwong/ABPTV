---
id: reductive_groups.geometric_almost_simple_definition
title: Geometric almost-simplicity and the ABPTV simplicity convention
kind: definition
status: formalized
primary_topic: AlgebraicGroups.ReductiveGroups
topics:
- AlgebraicGroups.ReductiveGroups
uses:
- affine_group_schemes.closed_normal_subgroups
- reductive_groups.geometric_borel_definition
- reductive_groups.semisimple_groups
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 1, p. 701, and Definition 1.1, p. 702
  - artifact: milne-algebraic-groups-2022
    locator: Definition 19.7, p. 399; corrected definition including semisimplicity,
      as recorded in the author's errata
generality:
  reviewed: true
  prompt: Does simplicity permit the finite central subgroup of a simply connected
    semisimple group?
  verdict: Only smooth connected closed normal subgroups are excluded. The condition
    does not assert that the center is trivial, and does not assert abstract simplicity
    of the real-point group.
tags:
- almost-simple-groups
- geometric-subgroups
- abptv
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ReductiveGroups.GeometricSubgroups
  declarations:
  - Langlands.ReductiveGroups.IsSemisimpleAlgebraicGroup
  - Langlands.ReductiveGroups.IsAlmostSimpleAlgebraicGroup
  - Langlands.ReductiveGroups.IsGeometricallyAlmostSimple
---

# Geometric almost-simplicity and the ABPTV simplicity convention

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Section 1, p. 701, and [Definition 1.1](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 702. This is standard algebraic background for the simplicity condition on the algebraic group used in these passages. ABPTV does not supply the general definition or proof given here; the original textbook sources below remain the primary references for that general statement.

Let $`K`$ be an algebraically closed field.

**Definition.** A smooth geometrically connected affine group scheme $`G`$
of finite type is **semisimple** if every smooth connected solvable closed
normal subgroup is trivial. This is the trivial-geometric-radical
condition, stated in terms of all such subgroups.

**Definition.** An **almost-simple algebraic group** over $`K`$ is a
noncommutative semisimple algebraic group $`G`$ such that every smooth
connected closed normal subgroup scheme of $`G`$ is either the trivial
subgroup or $`G`$ itself. Normality is understood
on every test-scheme point group, as in
[[node:affine_group_schemes.closed_normal_subgroups|normal subgroup schemes]].

Let $`k`$ be a field, let $`\overline{k}`$ be a specified algebraic closure,
and let $`G`$ be a group scheme over $`k`$.

**Definition.** The group $`G`$ is **geometrically almost simple** if its
actual base change

$$
G_{\overline{k}}=G\times_{\mathrm{Spec}\thinspace k}\mathrm{Spec}\overline{k}
$$

is almost simple in the preceding sense.

For the simply connected semisimple groups considered in ABPTV, this is
the simplicity convention. Finite central subgroups are permitted.
The term does not mean that $`G(k)`$ is an abstract simple group, and does
not impose triviality of the scheme-theoretic center.

**Reference.** J. S. Milne, *Algebraic Groups*, with the
semisimplicity clause in the
[author's correction](https://www.jmilne.org/math/Books/iag2errata.html).

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/AlgebraicGroups.ReductiveGroups/geometric_almost_simple_definition.md) includes supplementary proofs for this entry.
