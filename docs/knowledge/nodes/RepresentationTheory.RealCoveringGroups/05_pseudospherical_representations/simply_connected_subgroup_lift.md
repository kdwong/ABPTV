---
id: unitary_shimura.simply_connected_subgroup_lift
title: Canonical lifting of a simply connected subgroup
kind: lemma
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.covering_subgroups
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SimplyConnectedSubgroupLift
  declarations:
  - Langlands.RealCoveringGroups.existsUnique_covering_section_of_simplyConnected
verification:
  alignment: pending
---

# Canonical lifting of a simply connected subgroup

**Lemma.** Let $`p:E\to H`$ be a covering homomorphism of topological
groups. Suppose that $`H`$ is simply connected and locally path connected.
Then there is a unique continuous homomorphic section $`s:H\to E`$,
and its image is the identity component $`E^0`$. Consequently
$`p|_{E^0}:E^0\to H`$ is an isomorphism of topological groups.
In particular, the assertion applies to the inverse image of any
simply connected, locally path-connected subgroup under a double cover.

**Proof.** Lift the identity map of $`H`$ through $`p`$, choosing the identity
of $`E`$ over the identity of $`H`$. The two continuous maps
$`(x,y)\mapsto s(xy)`$ and $`(x,y)\mapsto s(x)s(y)`$ lift multiplication on
$`H\times H`$ and agree at $`(1,1)`$. Uniqueness on the connected product
gives $`s(xy)=s(x)s(y)`$.

The image of $`s`$ is connected and contains the identity. Conversely,
on $`E^0`$ the inclusion and $`s\circ p`$ are continuous lifts of $`p|_{E^0}`$
that agree at the identity, so they agree everywhere on $`E^0`$. Thus the
image of $`s`$ is $`E^0`$, and the restriction of $`p`$ and $`s`$ are continuous
inverse homomorphisms. Uniqueness of the section follows from uniqueness of
the lift of the identity. $`\square`$

**Corollary.** Let $`p:\widetilde G\to G`$ be a central double cover and
let $`B,M,A,N`$ be subgroups of $`G`$ with $`B=MAN`$. Let $`s_A`$ and
$`s_N`$ be homomorphic sections over $`A`$ and $`N`$. Then

$$
p^{-1}(B)=p^{-1}(M)s_A(A)s_N(N).
$$

**Proof.** If $`p(x)=man`$, then $`x(s_A(a)s_N(n))^{-1}`$ projects to
$`m`$, so it belongs to $`p^{-1}(M)`$. Conversely, a product of the
indicated form projects to $`MAN`$. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/05_pseudospherical_representations/simply_connected_subgroup_lift.md) includes supplementary proofs for this entry.
