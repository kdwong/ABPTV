---
id: unitary_shimura.type_b_exterior_tensor_multiplicity
title: Type B spherical exterior tensor multiplicities outside the joint maximal degrees
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_b_exterior_degrees
- unitary_shimura.orthogonal_product_split_diagonal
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
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBExteriorEmbedding
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBExteriorTensorDiagonal
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBExteriorTensorWeyl
  declarations:
  - Langlands.RealCoveringGroups.typeBSharedCoordinateInclusion
  - Langlands.RealCoveringGroups.typeBExteriorIndex
  - Langlands.RealCoveringGroups.mem_typeBExteriorIndex_shared
  - Langlands.RealCoveringGroups.mem_typeBExteriorIndex_additional
  - Langlands.RealCoveringGroups.typeBExteriorEmbedding
  - Langlands.RealCoveringGroups.typeBExteriorEmbedding_intertwines
  - Langlands.RealCoveringGroups.typeBExteriorDiagonalLift
  - Langlands.RealCoveringGroups.typeBExteriorDiagonalProjection
  - Langlands.RealCoveringGroups.typeBExteriorDiagonalLift_intertwines
  - Langlands.RealCoveringGroups.typeBExteriorTensorFixedEquiv
  - Langlands.RealCoveringGroups.typeBExteriorTensorSphericalEquiv
  - Langlands.RealCoveringGroups.typeBExteriorTensorSpherical_irreducible
verification:
  alignment: pending
---

# Type B spherical exterior tensor multiplicities outside the joint maximal degrees

Let $`J`$ be a nonempty finite ordered set of cardinality $`n`$ and put
$`J^+=\lbrace*\rbrace\sqcup J`$, with $`*`$ preceding the elements of $`J`$. Let $`N`$ be
the stabilizer of the split diagonal directions in
$`\mathrm{SO}(J^+)\times\mathrm{SO}(J)`$ and let $`M`$ be the
kernel of its action on those directions. Identify $`N/M`$ with the
signed permutation group on $`J`$. Denote its signed $`k`$-subset
representation by $`Q_k`$, and its total coordinate sign by $`\chi_J`$.

For a $`k`$-element subset $`S`$ of $`J`$ and $`a\in\lbrace0,1\rbrace`$, let
$`\widetilde S_0=S`$ and $`\widetilde S_1=\lbrace*\rbrace\cup S`$ as subsets of $`J^+`$.
The embedding of exterior powers takes $`e_S`$ to
$`e_{\widetilde S_a}`$. It is the exterior map of the shared coordinate
inclusion for $`a=0`$ and is followed by left exterior multiplication
by $`e_*`$ for $`a=1`$. A linear map acting by $`u`$ on the additional line
and by $`A`$ on the shared space therefore acts on the image of this
embedding by $`u^a\bigwedge^k A`$.

**Proposition.** Set $`V=\bigwedge^{k+a}\mathbb C^{J^+}\otimes \bigwedge^k\mathbb C^J`$. The map from the coefficient functions of
$`Q_k`$ to $`V`$ taking the function supported at $`S`$ with value one
there to $`e_{\widetilde S_a}\otimes e_S`$ intertwines the $`N`$-action
through $`N/M`$ with the twist of $`Q_k`$ by $`\chi_J^a`$.

**Proof.** The two shared blocks have the same coordinate permutation.
Their exterior reordering signs agree and cancel in the tensor
product. The remaining coefficient is the product of the Weyl signs
on $`S`$, together with $`\chi_J^a`$ from the additional line.
$`\square`$

**Proposition.** Suppose $`2(k+a)\le n+1`$ and $`2k\le n`$, and suppose
the pair $`(k+a,k)`$ differs from $`(\lfloor(n+1)/2\rfloor,\lfloor n/2\rfloor)`$.
Put $`l=k`$ if $`a=0`$ and $`l=n-k`$ if $`a=1`$. Then both $`V^M`$ and the
spherical multiplicity $`\mathrm{Hom}_M(V,\mathbb C)`$ are
isomorphic to the irreducible $`N/M`$-representation $`Q_l`$.

**Proof.** The fixed-vector support criterion in bounded degrees
excludes complementary shared subsets in these degrees. Hence the
diagonal tensors of the preceding proposition form a basis of $`V^M`$.
For $`a=1`$, complementation intertwines $`\chi_J\otimes Q_k`$ with
$`Q_{n-k}`$. The other case gives $`Q_k`$ directly. Since $`M`$ is finite,
restriction to the fixed vectors identifies the spherical multiplicity
with $`(V^M)^\vee`$. The coordinate bilinear form on $`Q_l`$ is nondegenerate
and invariant under signed permutations, so $`Q_l`$ is self-dual.
Irreducibility is the signed subset irreducibility theorem.
$`\square`$
