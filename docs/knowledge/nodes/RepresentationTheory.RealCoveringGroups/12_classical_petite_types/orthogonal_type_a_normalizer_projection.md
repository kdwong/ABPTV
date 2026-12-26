---
id: unitary_shimura.orthogonal_type_a_normalizer_projection
title: Projection from a split orthogonal normalizer to the type A normalizer
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.orthogonal_product_split_diagonal
- unitary_shimura.orthogonal_rank_one_rotations
- unitary_shimura.type_a_compact_weyl
- unitary_shimura.spherical_multiplicity_dual_invariants
- unitary_shimura.tensor_product_irreducibility
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalTypeANormalizerProjection
  declarations:
  - Langlands.RealCoveringGroups.orthogonalProductTypeANormalizerProjection
  - Langlands.RealCoveringGroups.orthogonalProductTypeANormalizerProjection_permutation
  - Langlands.RealCoveringGroups.exists_orthogonalProductTypeANormalizerProjection_lift
  - Langlands.RealCoveringGroups.orthogonalProductTypeANormalizerProjection_map_kernel
  - Langlands.RealCoveringGroups.orthogonalProductTypeAQuotientProjection
  - Langlands.RealCoveringGroups.orthogonalProductUnsignedWeylAction
  - Langlands.RealCoveringGroups.orthogonalProductUnsignedWeylAction_typeB
  - Langlands.RealCoveringGroups.typeD_splitWeylAction_ker_eq_splitAction
  - Langlands.RealCoveringGroups.orthogonalProductUnsignedWeylAction_typeD
  - Langlands.RealCoveringGroups.orthogonalProductTypeAQuotientProjection_permutation
  - Langlands.RealCoveringGroups.orthogonalProductTypeANormalizerProjection_quotient_surjective
  - Langlands.RealCoveringGroups.orthogonalProductSphericalMultiplicityEquiv_typeA_pullback
  - Langlands.RealCoveringGroups.exists_orthogonalProductSphericalMultiplicityEquiv_typeA_of_trivial_positive
  - Langlands.RealCoveringGroups.exists_typeD_sphericalMultiplicityEquiv_typeA_of_trivial_negative
verification:
  alignment: pending
---

# Projection from a split orthogonal normalizer to the type A normalizer

Let $`J`$ and $`U`$ be finite coordinate sets and put $`T=J\sqcup U`$.
Let $`N`$ be the compact stabilizer of the split diagonal directions
in $`\mathrm{SO}(T)\times\mathrm{SO}(J)`$, with the shared
coordinates indexed by $`J`$. Let $`M`$ be the kernel of its signed Weyl
action. Write $`N_A`$ for the compact normalizer of the full diagonal
Cartan in $`\mathrm{SL}(\mathbb R^J)`$, and write $`M_A`$ for the
intersection of that Cartan with $`N_A`$.

**Proposition.** Projection to the negative factor defines a
surjective homomorphism $`p:N\to N_A`$ and satisfies $`p(M)=M_A`$.
The induced map $`N/M\to N_A/M_A`$ is surjective and takes a signed
Weyl element to its underlying coordinate permutation. If a
representation of $`N`$ is obtained from a representation of
$`\mathrm{SO}(J)`$ via the negative factor, its spherical
multiplicity is the pullback of the corresponding type A
spherical multiplicity along this quotient map.

**Proof.** The split normalizer formula writes the two shared
blocks as signed permutation matrices with the same permutation.
The negative factor is therefore a type A compact normalizer
element. Its permutation is the permutation component of the
signed Weyl action. Conversely, for $`q\in N_A`$, place the same
orthogonal matrix $`q`$ in the two shared blocks and use the identity
on $`\mathbb R^U`$ in the positive factor. The determinant remains
one and the extension preserves the coordinate form. The
shared signs in the two blocks cancel. Thus the lift projects
to $`q`$ and has trivial Weyl sign. This proves surjectivity on
normalizers. If $`q\in M_A`$, its permutation is the identity and
the same lift belongs to $`M`$. Conversely, every element of $`M`$
has identity permutation, so its projection belongs to $`M_A`$.
The action on spherical multiplicities follows from the
[[node:unitary_shimura.spherical_multiplicity_dual_invariants|pullback comparison]].
$`\square`$

**Corollary.** Under the canonical signed Weyl identifications in type
$`B`$ and type $`D`$, the unsigned action is the projection to the
permutation of the shared coordinates.

**Proof.** Both maps send the class of a compact normalizer element
to the permutation of its shared columns. In type $`D`$, restricting
the signed action to the even signed permutation group preserves its
kernel, since inclusion in the full signed permutation group is
injective. $`\square`$

**Corollary.** Suppose $`E\otimes_{\mathbb C}F`$ is an external tensor product
of the two compact orthogonal factors, with $`E`$ irreducible and
the positive factor acting trivially on $`E`$. Then the full
spherical multiplicity of $`E\otimes_{\mathbb C}F`$ is the pullback of
the type A spherical multiplicity of $`F`$ along $`N/M\to N_A/M_A`$.

**Proof.** By the
[[node:unitary_shimura.tensor_product_irreducibility|scalar tensor equivalence]],
the restriction of $`E\otimes_{\mathbb C}F`$ to $`N`$ is equivalent to the
restriction of $`F`$ along the negative factor projection.
Precomposition identifies the spherical multiplicities. Apply
the proposition to the latter representation. $`\square`$

**Corollary.** Suppose $`T=J`$. If $`E\otimes_{\mathbb C} F`$ is an external tensor product of the two factors, with $`F`$ irreducible and the negative factor acting trivially on $`F`$, then its full spherical multiplicity is the pullback of the type $`A`$ spherical multiplicity of $`E`$ along the same quotient map.

**Proof.** Exchanging the equal compact factors preserves the split normalizer, preserves $`M`$, and induces the identity on $`N/M`$. Precomposition with the exchange therefore identifies the spherical multiplicities as representations of $`N/M`$. The tensor interchange identifies the representation after exchange with $`F\otimes_{\mathbb C}E`$, to which the preceding corollary applies. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OrthogonalTypeANormalizerProjection.lean#L178) includes supplementary proofs for this entry.
