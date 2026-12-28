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
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverPullback
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverDifference
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverPullbackMonodromy
  declarations:
  - Langlands.RealCoveringGroups.preimageCover
  - Langlands.RealCoveringGroups.preimageCover_proj
  - Langlands.RealCoveringGroups.preimageCover_z
  - Langlands.RealCoveringGroups.preimageCover_isGenuine_iff
  - Langlands.RealCoveringGroups.IsTopologicalDoubleCover
  - Langlands.RealCoveringGroups.IsTopologicalDoubleCover.preimageCover
  - Langlands.RealCoveringGroups.IsLieGroupDoubleCover
  - Langlands.RealCoveringGroups.IsLieGroupDoubleCover.isTopologicalDoubleCover
  - Langlands.RealCoveringGroups.doubleCoverPullbackSubgroup
  - Langlands.RealCoveringGroups.doubleCoverPullback
  - Langlands.RealCoveringGroups.doubleCoverPullbackToTotal
  - Langlands.RealCoveringGroups.doubleCoverPullback_commutes
  - Langlands.RealCoveringGroups.exists_coverLift_of_doubleCoverPullback
  - Langlands.RealCoveringGroups.isTopologicalDoubleCover_doubleCoverPullback
  - Langlands.RealCoveringGroups.DoubleCoverDifference.pathConnectedSpace_of_joined_kernel
  - Langlands.RealCoveringGroups.doubleCoverPullback_liftPath_returns_iff
  - Langlands.RealCoveringGroups.map_rankOneRotationLift_eq_of_coverHom
  - Langlands.RealCoveringGroups.doubleCoverPullback_rankOneRotation_returns_iff
  - Langlands.RealCoveringGroups.exists_doubleCoverPullback_section_of_not_pathConnected
---

# Topological and smooth central double covers

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Definition 1.1](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 702; [Definition 4.1](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 709. These passages specify the two-fold covering extension and allow the trivial covering in the general setting. The explicit topological and smooth conditions in this entry express that convention on the original groups.

Let $`G`$ and $`\widetilde G`$ be topological groups. Fix Ma's existing
algebraic central double cover $`p:\widetilde G\to G`$, with distinguished
central element $`\epsilon\ne1`$ and kernel $`\lbrace1,\epsilon\rbrace`$.

**Definition.** This extension is a **topological central double cover**
if its actual projection $`p`$ is a covering map. If $`G`$ and $`\widetilde G`$
are supplied finite-dimensional real Lie groups, it is a **smooth central
double cover** if, in addition, $`p`$ is smooth.

**Construction.** For a subgroup $`H\subseteq G`$, the restriction is the
algebraic central double cover

$$
p^{-1}(H)\longrightarrow H
$$

with the original projection restricted to this subgroup and distinguished
element $`\epsilon`$ regarded as an element of $`p^{-1}(H)`$.
If $`p`$ is a covering map, this restriction is a topological central double
cover for the subspace topologies.
For a representation $`\rho`$ of $`p^{-1}(H)`$, the existing genuine condition
for this restricted cover is exactly
$`\rho(\epsilon)v=-v`$ for every vector $`v`$, with the original kernel element
regarded as an element of the inverse-image subgroup.

**Proof.** Surjectivity and the kernel description are the corresponding
restriction results in
[[node:unitary_shimura.covering_subgroups|central covers over subgroups]].
Centrality and the order-two identity descend directly from their original
equations. The covering-map assertion is restriction to the inverse image
of $`H`$. $`\square`$

**Proposition.** Let $`p:\widetilde G\to G`$ be a topological central
double cover with distinguished kernel element $`\epsilon`$, and let
$`f:H\to G`$ be a continuous homomorphism of topological groups.
The subgroup $`P=\lbrace(h,g)\in H\times\widetilde G:f(h)=p(g)\rbrace`$
with its subspace topology is a topological central double cover
of $`H`$ under the first projection. Its distinguished kernel
element is $`(1,\epsilon)`$, and the second projection $`P\to\widetilde G`$
commutes with the two covering projections over $`f`$.

**Proof.** The homomorphism identities show that $`P`$ is a subgroup.
Surjectivity of the first projection follows from surjectivity of
$`p`$, and its kernel is $`\lbrace(1,1),(1,\epsilon)\rbrace`$. The latter element
is central. The product covering $`1_H\times p`$ restricts to a
covering of the graph of $`f`$. The graph is homeomorphic to $`H`$
by first projection, giving the asserted covering. The
commutativity follows from the definition of $`P`$. $`\square`$

**Lemma.** A topological central double cover of a path connected
topological group is path connected if the two points over the
identity can be joined by a path.

**Proof.** Given a point of the covering group, lift a path from
the base identity to its projection, starting at the covering
identity. If the endpoint differs from the given point, it is
its translate by the distinguished kernel element. Translate
the lifted path by that element and concatenate with the path
between the two points over the identity. $`\square`$

**Proposition.** In the pullback cover above, a loop at the
identity of $`H`$ lifts to a loop at the covering identity if and
only if its image under $`f`$ lifts to a loop at the identity of
$`\widetilde G`$. This applies to a full rotation in a rank-one
subgroup whenever its homomorphism into $`H`$ is carried by $`f`$
to the prescribed rank-one homomorphism into $`G`$.

**Proof.** Project the lifted path in $`P`$ to $`\widetilde G`$.
By uniqueness of path lifting, the result is the lift of the
image loop. The endpoint of the lifted path in $`P`$ has first
coordinate $`1`$. Thus it is the identity precisely when its
second coordinate is the identity. The full-rotation assertion
follows by composing the rotation path with the rank-one
homomorphisms. $`\square`$

**Corollary.** A continuous homomorphism of covers over a homomorphism
of base groups that intertwines the prescribed rank-one homomorphisms
also intertwines their lifted rotations starting at the identity.
In particular, it preserves the prescribed values at the half-turn.

**Proof.** The image of the source lift and the ambient lift have the
same projection and agree at parameter zero. Uniqueness of lifting on
the connected parameter space $`\mathbb R`$ gives equality. $`\square`$

**Corollary.** If $`H`$ is path connected, $`P`$ is path connected
precisely when some loop at the identity of $`H`$ has an image
whose lift in $`\widetilde G`$ ends at $`\epsilon`$. If $`H`$ is also
locally path connected and $`P`$ is disconnected, the projection
$`P\to H`$ admits a continuous homomorphic section.

**Proof.** A lift ending at $`(1,\epsilon)`$ joins the two
points above the identity, and the preceding lemma applies.
Conversely, a path joining these points projects to a loop
with this endpoint. In the disconnected case the path component
of the identity of $`P`$ is open and projects onto $`H`$ by path
lifting. Its intersection with the kernel is trivial, so its
projection is a bijective open homomorphism. The inverse gives
the section. $`\square`$

**Lemma.** Let $`q:\widetilde G\to G`$ be a central double cover with
distinguished kernel element $`\epsilon\ne1`$, and let $`f:H\to G`$ be a
homomorphism. Put $`P=H\times_G\widetilde G`$, with projections $`p_1,p_2`$.
Let $`p:W\to H`$ be a group homomorphism and $`s:W\to P`$ a continuous
homomorphism such that $`p_1s=p`$. Then $`fp`$ has a continuous lift
$`F:W\to\widetilde G`$ satisfying $`F(z)=\epsilon`$ whenever
$`s(z)=(1,\epsilon)`$.

**Proof.** Take $`F=p_2s`$. The defining equation of the fibre product gives
$`qF=fp_1s=fp`$, and the assertion about $`z`$ follows by projection. $`\square`$

**Corollary.** A continuous homomorphic section of $`p_1`$ gives a lift of $`f`$.
An isomorphism of topological double covers $`P\simeq W`$ over $`H`$ gives
a lift of $`fp`$ carrying the distinguished involution of $`W`$ to $`\epsilon`$,
where $`p:W\to H`$ is the prescribed cover.

**Proof.** In the first case take $`p=1_H`$. In the second case take $`s`$
to be the inverse isomorphism. $`\square`$

**Proposition.** Let $`H`$ be a Hausdorff, path connected and locally path
connected topological group with a continuous rank-one homomorphism for
each root of a finite reduced crystallographic root system. Fix a base
of this root system. Suppose that for every connected double cover of $`H`$,
the condition that a full rank-one rotation lifts to a loop depends only
on the length of its root, and some root rotation has a nonclosed lift.
Then some simple root rotation has a nonclosed lift in every connected
double cover. If two connected double covers agree on which simple
rotations lift to loops, they are equivalent over $`H`$.

**Proof.** Every root is Weyl conjugate to a simple root and hence has
the length of a simple root. For the second assertion, form the difference
cover by taking the fibre product of the two covers over $`H`$ and quotienting
by the diagonal subgroup generated by the pair of kernel involutions.
The lift in the difference cover closes whenever both original lifts have
the same return condition. Thus all simple rotations lift to loops in
the difference cover. The first assertion implies that this cover is
disconnected, so its projection admits a continuous homomorphic section.
Given a point $`x`$ of the first cover, there is a unique point $`y`$ of the
second cover above the same base point such that the class of $`(x,y)`$
is the value of the section. The assignment $`x\mapsto y`$ is a
homomorphism because the section is a homomorphism. It is bijective
by the same construction with the two covers interchanged. In local
trivializations, the section specifies a locally constant choice between
the two lifts, so the homomorphism and its inverse are continuous.
$`\square`$

The separate simple-root specializations are recorded in the reference edition. [Original simple-rotation comparisons](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SimpleRotationCoverDetection.lean).

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/DoubleCoverPullbackMonodromy.lean#L87) includes supplementary proofs for this entry.
