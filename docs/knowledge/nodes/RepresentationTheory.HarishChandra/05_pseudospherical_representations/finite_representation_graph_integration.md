---
id: unitary_shimura.finite_representation_graph_integration
title: Integration of a finite-dimensional Lie algebra action on a covering group
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.compact_representation_differential
- unitary_shimura.linear_rank_one_integration
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proposition 5.2, pp. 716-718
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.SmoothFiniteRepresentationUnits
  declarations:
  - Langlands.RealCoveringGroups.exists_smoothFiniteRepresentation_of_units
  - Langlands.RealCoveringGroups.exists_smoothFiniteRepresentation_on_graph
verification:
  alignment: pending
---

# Integration of a finite-dimensional Lie algebra action on a covering group

**Proposition.** Let $`K`$ be a connected finite-dimensional real Lie
group, let $`V`$ be a finite-dimensional complex vector space, and let
$`D:\mathrm{Lie}(K)\to\mathrm{End}_{\mathbb C}(V)`$ be a
homomorphism of real Lie algebras, where the endomorphism algebra has
the commutator bracket. There exist a connected Lie group $`L`$, a
smooth covering homomorphism $`q:L\to K`$, and a smooth representation
$`\mu`$ of $`L`$ on $`V`$ such that

$$
d\mu(X)=D(dq_1(X))\qquad(X\in\mathrm{Lie}(L)).
$$

Here $`d\mu(X)`$ is the differential of the action obtained by
differentiating its orbit maps.

**Proof.** Identify the Lie algebra of $`\mathrm{GL}(V)`$ with
$`\mathrm{End}_{\mathbb C}(V)`$ via the derivative of the inclusion
into the endomorphism algebra. The graph of $`D`$ is a Lie subalgebra of
$`\mathrm{Lie}(K\times\mathrm{GL}(V))`$. The Lie subgroup
theorem gives a connected immersed Lie subgroup $`L`$ integrating the
graph, with its intrinsic Lie group structure. Let $`q`$ and $`R`$ be the
projections of $`L`$ to $`K`$ and $`\mathrm{GL}(V)`$, respectively.

The differential $`dq_1`$ is invertible, since the first projection
restricts to an isomorphism from the graph of $`D`$ to $`\mathrm{Lie}(K)`$.
The inverse function theorem and translation show that $`q`$ is a local
diffeomorphism at every point. Its image is an open subgroup of the
connected group $`K`$, so $`q`$ is surjective. An identity neighborhood on
which $`q`$ is a diffeomorphism onto its image has disjoint translates by
the kernel, which cover the inverse image of that image. Translation
in $`K`$ gives the covering property over every point.

Define $`\mu(\ell)v=R(\ell)v`$ for $`\ell\in L`$ and $`v\in V`$. Evaluation
on $`v`$ is linear on the endomorphism algebra, so the orbit map is
smooth and its derivative in direction $`X`$ is evaluation of $`dR_1(X)`$
on $`v`$. The graph relation gives $`dR_1(X)=D(dq_1(X))`$. $`\square`$
