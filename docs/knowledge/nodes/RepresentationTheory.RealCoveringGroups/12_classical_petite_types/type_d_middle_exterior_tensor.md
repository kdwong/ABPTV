---
id: unitary_shimura.type_d_middle_exterior_tensor
title: Middle exterior tensor multiplicities in the equal orthogonal product
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.orthogonal_hodge_operator
- unitary_shimura.orthogonal_product_exterior_multiplicity
- unitary_shimura.signed_subset_representations
- unitary_shimura.spherical_multiplicity_dual_invariants
- unitary_shimura.tensor_product_irreducibility
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDMiddleExteriorTensor
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDMiddleExteriorSpherical
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDSphericalExteriorReduction
  declarations:
  - Langlands.RealCoveringGroups.typeDExteriorTensorHodgeLeft
  - Langlands.RealCoveringGroups.typeDExteriorTensorHodgeRight
  - Langlands.RealCoveringGroups.typeDMiddleHodgeFixedSubspace
  - Langlands.RealCoveringGroups.typeDMiddleHodgeSubrepresentation
  - Langlands.RealCoveringGroups.typeDMiddleHodgeFixedEquiv
  - Langlands.RealCoveringGroups.typeDMiddleHodgeFixed_irreducible
  - Langlands.RealCoveringGroups.typeDMiddleHodgeSphericalEquiv
  - Langlands.RealCoveringGroups.typeDMiddleHodgeSpherical_irreducible
  - Langlands.RealCoveringGroups.typeD_sphericalMultiplicity_classEquiv_of_exteriorEmbeddings
verification:
  alignment: pending
---

# Middle exterior tensor multiplicities in the equal orthogonal product

Let $`J`$ be a nonempty finite ordered set of cardinality $`2k`$. Let $`N`$
be the compact stabilizer of the split diagonal directions in the
equal orthogonal product and let $`M`$ be the kernel of its action on
those directions. Identify $`N/M`$ with the even signed permutation
group on $`J`$. Let $`V=\bigwedge^k \mathbb C^J\otimes \bigwedge^k \mathbb C^J`$, equipped with the exterior tensor action of
$`N`$. Write $`L=*\otimes 1`$ and $`R=1\otimes *`$, where $`*`$ is the Hodge
operator for the standard ordered volume.

**Proposition.** For $`a,b\in\mathbb C`$ with $`b^2=(-1)^k`$, projection
onto the diagonal coordinates identifies

$$
  V^M\cap\ker(L-a)\cap\ker(R-b)
$$

with the eigenspace of subset complementation of eigenvalue $`ab`$ in
the signed $`k`$-subset representation restricted to $`N/M`$. If also
$`a^2=(-1)^k`$, this is an irreducible representation of $`N/M`$.
Under these two square relations, the spherical multiplicity
$`\mathrm{Hom}_M(\ker(L-a)\cap\ker(R-b),\mathbb C)`$ is isomorphic to
the same irreducible representation.

**Proof.** By the determinant-one sign criterion, $`V^M`$ is the direct
sum of the span $`D`$ of the vectors $`e_S\otimes e_S`$ and the span $`C`$ of
the vectors $`e_S\otimes e_{J\setminus S}`$. The two sets of basis vectors
are disjoint because $`J`$ is nonempty. The Hodge operator $`R`$
interchanges $`D`$ and $`C`$. On $`D`$, the product $`LR`$ is simultaneous
complementation because the two orientation signs have product one.

Write $`u=x+y`$ with $`x\in D`$ and $`y\in C`$. The equation $`Ru=bu`$
implies $`y=b^{-1}Rx`$. Conversely, $`R^2=b^2\mathrm{id}`$
implies that $`u=x+b^{-1}Rx`$ satisfies $`Ru=bu`$ for every $`x\in D`$.
Since $`LR`$ commutes with $`R`$ and preserves $`D`$, the equation
$`LRu=ab\thinspace u`$ is equivalent to $`LRx=ab\thinspace x`$. For $`Ru=bu`$, the
equation $`LRu=ab\thinspace u`$ is equivalent to $`Lu=au`$. Hence the desired
identification is induced by diagonal projection. It is equivariant
by the signed column calculation. If $`a^2=(-1)^k`$, then $`(ab)^2=1`$,
so the even signed subset irreducibility theorem applies.
Restriction to the fixed vectors identifies the spherical multiplicity
with the contragredient of the corresponding fixed space, since the
finite group $`M`$ admits an averaging projection. The coordinate
bilinear form identifies the $`ab`$-eigenspace with its contragredient.
$`\square`$

**Corollary.** Let $`J`$ be a nonempty finite ordered set, and suppose
the two irreducible compact factors of an external tensor product
admit embeddings in exterior degrees $`r,s`$ with $`2r,2s\le |J|`$.
If the external tensor product has nonzero spherical multiplicity,
then $`r=s`$ and the multiplicity is irreducible. In nonmiddle degree
it is the signed $`r`$-subset representation restricted to the even
signed permutation group. In middle degree it is a complement
eigenspace of that representation.

**Proof.** Restrict and tensor the two embeddings. A nonzero
$`M`$-fixed vector supplied by spherical duality maps to a nonzero
vector in the exterior tensor. The fixed-vector degree criterion
forces $`r=s`$. If $`2r=|J|`$, choose the embeddings into Hodge
eigenspaces separately in the two factors. Their tensor takes
values in the joint Hodge eigenspace, as both Hodge equations
hold on every pure tensor. In nonmiddle degree use the full
exterior tensor. The corresponding ambient multiplicity is
irreducible, so the [[node:unitary_shimura.spherical_multiplicity_dual_invariants|injective intertwiner comparison]]
identifies it with the original multiplicity. $`\square`$
