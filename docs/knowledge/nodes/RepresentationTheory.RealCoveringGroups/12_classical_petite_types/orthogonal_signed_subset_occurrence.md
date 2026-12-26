---
id: unitary_shimura.orthogonal_signed_subset_occurrence
title: Signed subset classes in orthogonal spherical multiplicities
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_b_exterior_tensor_multiplicity
- unitary_shimura.orthogonal_product_exterior_multiplicity
- unitary_shimura.spherical_multiplicity_dual_invariants
- unitary_shimura.signed_subset_representations
- unitary_shimura.spherical_petite_realization
- unitary_shimura.orthogonal_exterior_tensor_level
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalSignedSubsetOccurrence
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactSignedRealization
  declarations:
  - Langlands.RealCoveringGroups.exists_typeBExteriorTensorSphericalEmbedding
  - Langlands.RealCoveringGroups.exists_typeDExteriorTensorSphericalEmbedding
  - Langlands.RealCoveringGroups.exists_typeBCompactSignedRealization
  - Langlands.RealCoveringGroups.exists_typeDCompactSignedRealization
verification:
  alignment: pending
---

# Signed subset classes in orthogonal spherical multiplicities

Let $`J`$ be a set of $`n>0`$ shared coordinates. In the odd orthogonal product the positive coordinate set is $`J\sqcup\lbrace*\rbrace`$, and in the equal orthogonal product both coordinate sets are $`J`$. Let $`N`$ be the [[node:unitary_shimura.orthogonal_product_split_diagonal|stabilizer of the split diagonal directions]] and $`M`$ the kernel of the signed coordinate action of $`N`$. For an exterior tensor $`E`$, its spherical multiplicity is $`\mathrm{Hom}_M(E,\mathbb C)`$ with the action of $`N/M`$ by inverse translation in the argument.

**Proposition.** In type $`B_n`$, for every $`0\leq l\leq n`$ the signed subset representation $`Q_l`$ embeds in the spherical multiplicity of an exterior tensor of degrees $`r,k`$ with $`2r\leq n+1`$ and $`2k\leq n`$. In type $`D_n`$, the restriction of $`Q_k`$ to the even signed group embeds in the spherical multiplicity of the exterior tensor of degrees $`k,k`$. In particular, for $`2k=n`$ both complement eigenspaces embed.

**Proof.** In type $`B_n`$, a $`k`$-element subset $`S`$ of shared coordinates maps to the tensor of the two coordinate wedges for $`S`$, with $`*`$ optionally inserted in the first wedge. Each such tensor is fixed by $`M`$. The resulting map is injective because the images are distinct basis vectors. Inserting $`*`$ multiplies the signed subset action by the total sign. Without insertion, take $`k=l`$ if $`2l\leq n`$. With insertion, take $`k=n-l`$ if $`2l>n`$. In the latter case the complement map identifies the representation twisted by the total sign with $`Q_l`$. The stated degree inequalities hold in both cases. By Maschke's theorem the resulting embedding into the fixed vectors has an equivariant retraction. Dualization of this retraction, together with the self-duality of $`Q_l`$, gives the required injection into the spherical multiplicity.

In type $`D_n`$, the map from fixed vectors to the coefficients of the diagonal tensors is equivariant for the signed subset action and is surjective. Indeed, each diagonal basis tensor is fixed by $`M`$ and projects to the corresponding coordinate vector. The dual map is injective, and the coordinate bilinear form identifies the signed subset representation with its dual. At $`2k=n`$, each complement eigenspace is an invariant subspace of the resulting copy of the even signed subset representation. $`\square`$

**Corollary.** Fix a family of compact Lie algebra elements, each of which is the tangent of a standard paired or doubled orthogonal rotation up to sign. Each irreducible signed class in the proposition embeds in the spherical multiplicity of a smooth irreducible representation of the compact product of level at most two for the given family.

**Proof.** The [[node:unitary_shimura.orthogonal_exterior_tensor_level|exterior tensor level bound]] applies to the tensor that contains the given class in its spherical multiplicity. The [[node:unitary_shimura.spherical_petite_realization|compact summand comparison]] gives a smooth irreducible compact summand with an embedding of that class in its spherical multiplicity. The summand inherits the level bound. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OrthogonalSignedSubsetOccurrence.lean#L219) includes supplementary proofs for this entry.
