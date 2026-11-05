---
id: unitary_shimura.notation
title: "Split real groups, central covers, and Hermitian modules"
kind: definition
status: formalized
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - affine_group_schemes.algebraic_group_definition
  - affine_group_schemes.points_form_group
  - tori.split_torus
  - reductive_groups.borel_subgroups
  - linear_algebraic_groups.lie_algebra_of_algebraic_group
  - root_data.root_systems
  - root_data.weyl_groups
  - unitary_shimura.covering_subgroups
  - unitary_shimura.invariant_hermitian_forms
  - affine_group_schemes.real_points_topology
  - reductive_groups.central_isogeny_definition
  - unitary_shimura.cartan_involutions
  - unitary_shimura.smooth_locally_finite
  - unitary_shimura.harish_chandra_modules
  - unitary_shimura.cartan_decomposition
  - affine_group_schemes.closed_normal_subgroups
  - reductive_groups.geometric_borel_definition
  - reductive_groups.geometric_almost_simple_definition
  - root_data.lie_root_system
  - unitary_shimura.split_real_group_definition
  - unitary_shimura.central_double_cover_definition
  - unitary_shimura.hermitian_harish_chandra_modules
  - unitary_shimura.lie_group_differential
  - affine_group_schemes.real_points_closed_immersion
  - reductive_groups.unipotent_radical_definition
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 1, pp. 701-704; Definition 4.1, pp. 709-710; Definition 4.9,
      pp. 711-712; Theorem 13.10, p. 738
  - artifact: mit-18-757-2023-lecture5
    locator: Definitions 5.1 and 5.7, pp. 28 and 30; standard Harish-Chandra-module
      convention
generality:
  reviewed: true
  prompt: "Are all compatible choices defined on the actual carriers, with the extra Lie-theoretic hypotheses explicit and the original existence assertions retained separately?"
  verdict: "The conditional definitions retain the original schemes, points, subgroup inclusions, covering projection, root system, and representations. Tangent semisimplicity, Killing nondegeneracy, Cartan and triangularization hypotheses, and actual differential comparisons are explicit. Three separate staged theorem goals retain the unproved existence and comparison assertions; admission of this definition does not certify their derivation from the algebraic assumptions alone."
tags:
  - unitary-shimura
  - abptv
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.Notation
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactTypes
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RootParameters
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicSubgroupNotation
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralDoubleCover
  declarations:
  - Langlands.RealCoveringGroups.cartanFixedSubgroup
  - Langlands.RealCoveringGroups.borelThetaIntersection
  - Langlands.RealCoveringGroups.compactCartanIntersection
  - Langlands.RealCoveringGroups.cartanIdentityComponent
  - Langlands.RealCoveringGroups.mem_cartanFixedSubgroup
  - Langlands.RealCoveringGroups.mem_borelThetaIntersection
  - Langlands.RealCoveringGroups.mem_borelThetaIntersection_iff
  - Langlands.RealCoveringGroups.borelThetaIntersection_map
  - Langlands.RealCoveringGroups.mem_compactCartanIntersection
  - Langlands.RealCoveringGroups.compactCartanIntersection_eq
  - Langlands.RealCoveringGroups.mem_cartanIdentityComponent
  - Langlands.RealCoveringGroups.cartanIdentityComponent_le
  - Langlands.RealCoveringGroups.CompactType
  - Langlands.RealCoveringGroups.compactTypeMk
  - Langlands.RealCoveringGroups.compactTypeMk_eq_iff
  - Langlands.RealCoveringGroups.IsSubgroupLieAlgebra
  - Langlands.RealCoveringGroups.subgroupLieAlgebraEquiv
  - Langlands.RealCoveringGroups.subgroupLieAlgebraEquiv_apply
  - Langlands.RealCoveringGroups.subgroupParameterEquiv
  - Langlands.RealCoveringGroups.subgroupParameterEquiv_apply
  - Langlands.RealCoveringGroups.rootsInLieSubalgebra
  - Langlands.RealCoveringGroups.IsBorelPositiveSystem
  - Langlands.RealCoveringGroups.complexParameterRepresentation
  - Langlands.RealCoveringGroups.complexParameterRepresentation_apply
  - Langlands.RealCoveringGroups.complexParameterRepresentation_reflection_apply
  - Langlands.RealCoveringGroups.subgroupComplexParameterRepresentation
  - Langlands.RealCoveringGroups.subgroupComplexParameterRepresentation_apply
  - Langlands.RealCoveringGroups.subgroupComplexParameterRepresentation_reflection_apply
  - Langlands.RealCoveringGroups.unipotentRadicalRealPoints
  - Langlands.RealCoveringGroups.mem_unipotentRadicalRealPoints
  - Langlands.RealCoveringGroups.unipotentRadicalRealPoints_le
  - Langlands.RealCoveringGroups.IsConnectedLieGroupDoubleCover
---

# Split real groups, central covers, and Hermitian modules

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Section 1, pp. 701-704; [Definition 4.1](https://doi.org/10.1090/S0894-0347-06-00530-3), pp. 709-710; [Definition 4.9](https://doi.org/10.1090/S0894-0347-06-00530-3), pp. 711-712; [Theorem 13.10](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 738. These passages supply the groups, subgroups, covers, compact types, and invariant-form conventions. The full Harish-Chandra-module definition is standard background from the separately cited [MIT 18.757, Lecture 5, Definitions 5.1 and 5.7, pp. 28 and 30](https://ocw.mit.edu/courses/18-757-representations-of-lie-groups-fall-2023/mit18_757_f23_lec05.pdf); those page numbers and definition numbers are not from ABPTV.

This entry defines compatible choices on the specified actual groups.
It does not assert that these choices have been constructed from the
algebraic hypotheses alone. The corresponding assertions are retained as
the separate theorem goals on
[[node:unitary_shimura.real_points_lie_structure|real-point Lie structures]],
[[node:unitary_shimura.borel_cartan_comparison|Borel and Cartan comparisons]],
and [[node:unitary_shimura.connected_double_cover_existence|existence and uniqueness of the connected double cover]].

Let \(\mathbf G\) be a connected, simple, algebraically simply connected
[[node:affine_group_schemes.algebraic_group_definition|algebraic group]] over
\(\mathbb R\), split over \(\mathbb R\), and put \(G=\mathbf G(\mathbb R)\).
Here real points have the meaning of the existing
[[node:affine_group_schemes.points_functor_definition|functor of points]].
The algebraic assumptions are combined in the
[[node:unitary_shimura.split_real_group_definition|split simply connected almost-simple real group condition]].
Its splitness condition uses a split torus whose actual complexification
is maximal among all complex torus subgroups.
The [[node:reductive_groups.geometric_almost_simple_definition|simplicity condition]]
is geometric almost-simplicity and permits a finite center.
[[node:reductive_groups.geometric_borel_definition|Borel subgroups]] are defined
by maximality after actual extension to an algebraic closure. The underlying
[[node:affine_group_schemes.closed_normal_subgroups|subgroup schemes]] use the
existing group objects and their subobjects.
Algebraic simple connectedness is expressed by requiring every central
isogeny \(\mathbf H\to\mathbf G\) from a smooth geometrically connected
affine algebraic group to be an isomorphism. Here a central isogeny is a
finite faithfully flat group-scheme homomorphism whose kernel is central
on every test-scheme point group. This condition does not assert
topological simple connectedness of \(G\).
The all-test-scheme formulation is given in
[[node:reductive_groups.central_isogeny_definition|central isogenies and algebraic simple connectedness]].
The real points carry the
[[node:affine_group_schemes.real_points_topology|regular-function topology]],
for which they form a Hausdorff topological group in the affine case.
[[node:affine_group_schemes.real_points_closed_immersion|Closed immersions on real points]]
give closed embeddings for this topology. Construction of the compatible
smooth manifold structure on these same points remains a separate theorem.
For the following Lie-theoretic definitions, supply finite-dimensional
Hausdorff real Lie-group structures on these same carriers with these topologies.
The subgroup inclusions used below are required to be smooth, with
injective differential at the identity.
Fix a [[node:unitary_shimura.cartan_involutions|Cartan involution]] \(\theta\), put \(K=G^\theta\), and choose a real Borel
subgroup $\mathbf B$ with point-image subgroup \(B\subseteq G\).
Choose a subgroup $\mathbf N\subseteq\mathbf B$ satisfying the
[[node:reductive_groups.unipotent_radical_definition|unipotent-radical condition]].
Its real-point image under the composite inclusion into $\mathbf G$ is
denoted by $N$. Equivalently, its elements are precisely the points
factoring through both inclusions; in particular, $N\subseteq B$. Put
\[
A=B\cap\theta(B),\qquad M=A\cap K,\qquad A^0=(A)^0.
\]
Thus \(A\) denotes the entire intersection, whereas \(A^0\) denotes
its identity component. Its identification with a full split Cartan
subgroup is included in the Borel--Cartan comparison theorem goal.
Write \(\mathfrak a=\operatorname{Lie}(A)\),
\(\mathfrak g_0=\operatorname{Lie}(G)\),
\(\mathfrak g=\mathbb C\otimes_{\mathbb R}\mathfrak g_0\), and
\(\mathfrak a^*_{\mathbb C}=\operatorname{Hom}_{\mathbb R}(\mathfrak a,\mathbb C)\).
Let \(\Delta\subset\mathfrak a^*\) be the root system, choose the positive
roots determined by \(B\), and let \(W\) be its Weyl group. The action on
parameters is \((w\nu)(H)=\nu(w^{-1}H)\).
The Cartan Lie subalgebra and the Borel Lie subalgebra are identified with
the ranges of the actual differentials of the inclusions of $A$ and $B$,
respectively. Their linear identifications are induced by those
differentials. Assume explicitly that $\mathfrak g_0$ is finite dimensional
and semisimple with nondegenerate Killing form, that the image of
$\operatorname{Lie}(A)$ is a Cartan
subalgebra, and that its adjoint action is triangularizable over
$\mathbb R$. In particular, neither an unrelated Cartan subalgebra nor
an independently chosen root system is part of this notation. The roots
determined by $B$ are defined by the condition that their root spaces lie
in its actual Lie subalgebra. The assertion that these roots form a
positive system is a separate theorem. A specified base of the existing
canonical root system is compatible with $B$ precisely when its positive
roots are exactly this root-space-containment subset.
The [[node:unitary_shimura.cartan_decomposition|Cartan eigenspace decomposition]]
gives the direct sum and bracket relations for a specified Lie involution.
The [[node:unitary_shimura.lie_group_differential|actual differential of a smooth automorphism]]
with smooth inverse preserves the tangent Lie bracket and gives the
group-to-Lie-algebra Cartan comparison.
The [[node:root_data.lie_root_system|Lie-root construction and Weyl evaluation]]
use the actual Cartan subalgebra and canonical root system. Their comparison
with the roots of the algebraic torus remains a separate theorem.

**Lemma.** If $\theta$ is involutive, then $\theta(A)=A$ and
$x\in A$ if and only if $x\in B$ and $\theta(x)\in B$. For every
automorphism $\theta$, one has $M=B\cap K$ and $A^0\subseteq A$.

**Proof.** Involutivity interchanges the two subgroups in
$B\cap\theta(B)$. If $x\in B\cap K$, then
$x=\theta(x)\in\theta(B)$, giving $x\in A\cap K$; the reverse
inclusion follows from $A\subseteq B$. The identity component is, by
definition, a subgroup of $A$. $\square$

**Lemma.** On complex-valued real-linear parameters, pullback along the
canonical Weyl action is a complex-linear representation. If $s_\alpha$
is a root reflection and $\alpha^\vee$ its canonical coroot, then
$$
(s_\alpha\nu)(H)=\nu(H)-\alpha(H)\nu(\alpha^\vee).
$$
For parameters on the actual tangent space of $A$, this action is
transported by its actual inclusion differential.

**Proof.** The coweight maps compose in the reverse order, so their
pullbacks compose in the stated order. The reflection identity follows
by evaluating $\nu$ on $H-\alpha(H)\alpha^\vee$. The tangent-parameter
statement follows by conjugating by the differential-induced linear
equivalence. $\square$

A **central double cover** of \(G\) is a surjective covering homomorphism
\(p:\widetilde G\to G\) whose kernel is the central subgroup
\(\{1,\epsilon\}\), with \(\epsilon\ne1\). Write
\(\widetilde H=p^{-1}(H)\) for a subgroup \(H\subseteq G\).
A representation \(\pi\) of \(\widetilde H\) is **genuine** if
\(\pi(\epsilon)=-\operatorname{id}\).
The restriction of the covering projection to \(\widetilde H\) is described by
[[node:unitary_shimura.covering_subgroups|central covers over subgroups]].
For Lie-group statements, the actual covering projection is also smooth.
The [[node:unitary_shimura.central_double_cover_definition|topological and smooth central-cover definitions]]
retain the original extension, restricted projection, and distinguished
kernel element in the subgroup cover.
For the principal theorems, \(\widetilde G\) is the connected nontrivial
double cover of \(G\): the smooth central-cover condition is supplemented
by connectedness of the same total group. Existence and uniqueness are
separate assertions. A trivial double cover is allowed in statements that
explicitly treat the linear case.

For the following compact-representation definitions, supply the indicated
compatible finite-dimensional Lie-group structure on the actual subgroup
$\widetilde K=p^{-1}(K)$, and require this subgroup to be compact.
The compact-group homomorphism into $G$ is the actual map
$p\circ\iota$, where $\iota:\widetilde K\hookrightarrow\widetilde G$
is the subgroup inclusion.

A **Harish-Chandra module** for \((\mathfrak g,\widetilde K)\) is a complex
\(\mathfrak g\)-module \(V\), finitely generated over the universal
enveloping algebra \(U(\mathfrak g)\), with a compatible locally finite
smooth action of \(\widetilde K\), such that every irreducible
\(\widetilde K\)-representation occurs with finite multiplicity. Compatibility
is understood as follows. For each \(v\in V\), the span of its
\(\widetilde K\)-orbit is finite dimensional, and the action on this span
is smooth for its usual finite-dimensional topology. The differential on
each such span agrees with the Lie algebra action under the map
\(\operatorname{Lie}(\widetilde K)\to\mathfrak g_0\) induced by \(p\)
and the inclusion \(K\subseteq G\). In addition,
\(k(Xv)=(\operatorname{Ad}(k)X)(kv)\).
Here \(\operatorname{Ad}(k)\) denotes \(\operatorname{Ad}(p(k))\),
extended complex linearly to \(\mathfrak g\).
The finite-multiplicity condition means explicitly that
\(\dim_{\mathbb C}\operatorname{Hom}_{\widetilde K}(\tau,V)<\infty\)
for every smooth irreducible finite-dimensional compact representation \(\tau\).
A **compact type** is an isomorphism class of smooth irreducible finite-dimensional
complex representations of \(\widetilde K\).
Smooth local finiteness and finite multiplicities are specified in
[[node:unitary_shimura.smooth_locally_finite|smooth compact actions]].
The map \(\widetilde K\to G\) has finite kernel. The definition for such
compact-group maps is given in
[[node:unitary_shimura.harish_chandra_modules|Harish-Chandra modules with finite-kernel compact maps]].

A **Hermitian form** is a conjugate-linear-in-the-first-variable,
linear-in-the-second-variable form \(h\) with
\(h(w,v)=\overline{h(v,w)}\). It is **invariant** when
\[
h(kv,kw)=h(v,w),\qquad h(Xv,w)+h(v,Xw)=0
\]
for every \(k\in\widetilde K\) and \(X\in\mathfrak g_0\).
A Harish-Chandra module is **unitarizable** when it admits a positive definite
invariant Hermitian form. The assertion that such a module is infinitesimally
equivalent to a unitary group representation uses the standard unitarization
theorem for Harish-Chandra modules and is retained as a separate prerequisite.
The form and its invariance conditions are given separately in
[[node:unitary_shimura.invariant_hermitian_forms|invariant Hermitian forms
and unitarizability of specified actions]].
A **Hermitian Harish-Chandra module** is a Harish-Chandra module equipped
with a nondegenerate invariant Hermitian form. The
[[node:unitary_shimura.hermitian_harish_chandra_modules|Hermitian and unitarizable Harish-Chandra conditions]]
retain the full smooth compact action, differential compatibility,
admissibility, and enveloping-algebra finite generation.

Throughout the statements below, equality of irreducible representations
means isomorphism. Positive semidefiniteness means
$\operatorname{Re}h(v,v)\geq0$ for every $v$ and permits nonzero radical
vectors. Positive definiteness requires $\operatorname{Re}h(v,v)>0$
for every $v\ne0$.
