---
id: unitary_shimura.type_b_petite_table
title: Spherical petite compact types of the split odd spin group
kind: lemma
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_b_original_cartan
- unitary_shimura.orthogonal_rank_one_rotations
- unitary_shimura.orthogonal_exterior_tensor_level
- unitary_shimura.type_b_exterior_tensor_multiplicity
- unitary_shimura.type_b_middle_exterior_hodge
- unitary_shimura.orthogonal_type_a_normalizer_projection
- unitary_shimura.orthogonal_exterior_weights
- unitary_shimura.trivial_spherical_petite_type
- classical_and_exceptional_groups.spin_path_connected
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 12.9, p. 734
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBPetiteExteriorRows
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalPetiteTable
  declarations:
  - Langlands.RealCoveringGroups.typeB_exterior_petite
  - Langlands.RealCoveringGroups.typeB_middle_exterior_petite
  - Langlands.RealCoveringGroups.exists_typeBOriginal_petiteTable_projection
verification:
  alignment: pending
---

# Spherical petite compact types of the split odd spin group

The three compact families in [[result:12.9]] consist of irreducible
petite representations of the maximal compact group, with the full
spherical multiplicities stated there. The proof uses the same
compact normalizer quotient in every family.

**Proof.** Put $`P=\mathbb C^{n+1}`$ and $`Q=\mathbb C^n`$, with the
standard orthogonal forms. The exterior types are the compact
exterior tensors of degrees $`(k,k)`$ and $`(k+1,k)`$, respectively.
In maximal joint degree use the Hodge eigenspace on the
even-dimensional factor. The prescribed orthogonal highest-weight
lines determine the sign on this eigenspace. The standard paired
and doubled root rotations have level at most two on the exterior
tensors. The Hodge eigenspaces inherit this bound.

The normalizer computations identify the full fixed-vector
representations with the signed subset representations of degrees
$`k`$ and $`n-k`$, respectively. An equal-support exterior basis vector
generates the full exterior tensor under the compact product.
Its image under Hodge projection generates the respective eigenspace.
An equivariant projection to a nonzero compact summand therefore
acts nontrivially on the fixed space. Irreducibility of that fixed
space as a Weyl module forces the projection to be the identity.
The compact cyclicity argument establishes irreducibility in each
case. The signed subset representations are self-dual.

The remaining family uses the square of the negative-factor
highest exterior vector. The negative projection maps the compact
Cartan kernel onto the even sign group in the negative factor.
The resulting quotient map is the permutation quotient.
The full multiplicity is therefore the inflation of the two-row
Specht module in the type A exterior-square calculation.
Degree zero is the trivial representation.

For the original spin group, the matrix comparison preserves the
prescribed split Cartan and sends the normalized compact generators
to the paired or doubled generators. Compact pullback preserves
irreducibility, the differential level bound, and the full
multiplicity on the corresponding Weyl quotient. In rank one the
only rotation is a doubled positive plane rotation. Both middle
weights of the two-dimensional positive factor occur and each
has the sign Weyl multiplicity. This completes the proof. $`\square`$

The earlier Lean edition contains supporting arguments in [`TypeBPetiteSingleFactor.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeBPetiteSingleFactor.lean#L107) and [`TypeBPetiteTableTransport.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeBPetiteTableTransport.lean#L49).
