---
id: unitary_shimura.orthogonal_product_exterior_multiplicity
title: Nonmiddle exterior tensor multiplicities in the equal orthogonal product
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.orthogonal_product_split_diagonal
- unitary_shimura.exterior_tensor_compact_orbit
- unitary_shimura.signed_subset_representations
- unitary_shimura.spherical_multiplicity_dual_invariants
- unitary_shimura.type_c_exterior_tensor_weyl
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDExteriorTensorWeyl
  declarations:
  - Langlands.RealCoveringGroups.typeDExteriorTensorRepresentationOfDegrees
  - Langlands.RealCoveringGroups.typeDExteriorTensorRepresentation
  - Langlands.RealCoveringGroups.typeD_exteriorTensor_degrees_eq_of_nonzero_invariant
  - Langlands.RealCoveringGroups.mem_typeDExteriorTensor_invariants_iff_support
  - Langlands.RealCoveringGroups.typeDExteriorTensorDiagonal_map
  - Langlands.RealCoveringGroups.typeDExteriorTensorFixedEquiv
  - Langlands.RealCoveringGroups.typeDExteriorTensorSphericalEquiv
  - Langlands.RealCoveringGroups.typeDExteriorTensorSpherical_irreducible
verification:
  alignment: pending
---

# Nonmiddle exterior tensor multiplicities in the equal orthogonal product

Let $`J`$ be a nonempty finite ordered set, with $`n=|J|`$. Let $`N`$ be
the compact stabilizer of the split diagonal directions in
$`\mathrm{SO}(J)\times\mathrm{SO}(J)`$ with identical
positive and negative coordinate labels. Let $`M`$ be the kernel of
its action on those directions. The split diagonal comparison
identifies $`N/M`$ with the even signed permutation group on $`J`$.
For $`k\ge 0`$, let $`V_k`$ be the external tensor product of the two
$`k`$th exterior powers of the complex defining representations,
restricted to $`N`$.

**Proposition.** In every degree, $`V_k^M`$ is the span of the exterior
coordinate tensors with equal or complementary subset indices. Projection
onto the diagonal coordinates intertwines the action of $`N`$ with the signed
subset action through $`N/M`$. If $`2k\ne n`$, the representation of $`N/M`$ on
$`V_k^M`$ is the restriction of the signed $`k`$-subset representation
to the even signed permutation group on $`J`$. The same assertion
holds for $`\mathrm{Hom}_M(V_k,\mathbb C)`$ with the spherical
multiplicity action. Both representations are irreducible when
$`k\le n`$.

**Proof.** The kernel description and the determinant condition
identify $`M`$ with the simultaneous determinant-one diagonal
sign matrices on the two factors. Write $`e_S`$ for the coordinate
exterior vector of a $`k`$-subset $`S\subseteq J`$. The determinant-one
sign criterion says that a tensor is $`M`$-fixed if and only if its
coefficient at $`e_S\otimes e_T`$ vanishes whenever $`S\ne T`$ and
$`T\ne J\setminus S`$. The
complementary case forces $`2k=n`$. Hence the diagonal coefficients
identify $`V_k^M`$ with the space of functions on the $`k`$-subsets.

An element of $`N`$ acts in the two factors by signed columns with a
common permutation $`\sigma`$. On the diagonal tensors the two
exterior reordering signs cancel. The coefficient on $`e_{\sigma S} \otimes e_{\sigma S}`$ is the product, over $`j\in S`$, of the two
column signs. These products are the coordinate signs of the
image in $`N/M`$, indexed by their target coordinates. The same
permutation in the two factors preserves the span of tensors with
unequal indices, so the diagonal coordinate map is equivariant in
every degree. Spherical duality identifies
$`\mathrm{Hom}_M(V_k,\mathbb C)`$ with $`(V_k^M)^*`$.
The signed subset action preserves the standard coordinate
bilinear form, so it is self-dual. The even signed subset
irreducibility theorem applies when $`k\le n`$ and $`2k\ne n`$.
$`\square`$

**Corollary.** Let $`V_{r,s}`$ denote the analogous external tensor
with exterior degrees $`r`$ and $`s`$. If $`2r\le n`$, $`2s\le n`$,
and $`V_{r,s}^M\ne 0`$, then $`r=s`$.

**Proof.** A nonzero fixed tensor has a nonzero coefficient at some
$`e_S\otimes e_T`$. The determinant-one sign condition gives $`S=T`$
or $`T=J\setminus S`$. In the first case the degrees are equal. In
the second case $`r+s=n`$, which together with the two degree bounds
implies $`r=s=n/2`$. $`\square`$
