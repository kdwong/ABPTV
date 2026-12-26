---
id: unitary_shimura.orthogonal_compact_spherical_classification
title: Spherical multiplicities of the standard split orthogonal compact products
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.orthogonal_exterior_weights
- unitary_shimura.type_b_middle_exterior_hodge
- unitary_shimura.type_d_middle_exterior_tensor
- unitary_shimura.orthogonal_one_factor_spherical_multiplicity
- unitary_shimura.orthogonal_type_a_normalizer_projection
- unitary_shimura.orthogonal_weyl_petiteness
- unitary_shimura.orthogonal_signed_subset_occurrence
- unitary_shimura.orthogonal_compact_two_row_realization
- unitary_shimura.orthogonal_product_split_diagonal
- unitary_shimura.spherical_central_quotient
- unitary_shimura.petite_type_sets
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactSphericalClassification
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactWeylPetiteness
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactWeylRealization
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactPetiteClassification
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBCompactPetiteFromCurves
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalSphericalPetiteTransport
  declarations:
  - Langlands.RealCoveringGroups.typeB_sphericalMultiplicity_classEquiv_of_referenceRotationBounds
  - Langlands.RealCoveringGroups.typeD_sphericalMultiplicity_classEquiv_of_referenceRotationBounds
  - Langlands.RealCoveringGroups.exists_typeB_compactSpherical_irreducible_and_weylPetite
  - Langlands.RealCoveringGroups.exists_typeD_compactSpherical_irreducible_and_weylPetite
  - Langlands.RealCoveringGroups.exists_typeBCompactWeylRealization
  - Langlands.RealCoveringGroups.exists_typeDCompactWeylRealization
  - Langlands.RealCoveringGroups.exists_typeB_compactSpherical_petite_iff_and_individual
  - Langlands.RealCoveringGroups.typeB_compactSpherical_petite_iff_and_individual_of_curves
  - Langlands.RealCoveringGroups.exists_typeD_compactSpherical_petite_iff_and_individual
  - Langlands.RealCoveringGroups.exists_orthogonalSphericalPetite_eq_and_individual_of_comparison
verification:
  alignment: pending
---

# Spherical multiplicities of the standard split orthogonal compact products

Let $`J`$ be a finite set of $`n`$ shared coordinates. Let $`K`$ be the
orthogonal compact product with positive coordinate set
$`\lbrace*\rbrace\sqcup J`$ in type $`B`$ and $`J`$ in type $`D`$, and with negative
coordinate set $`J`$ in both cases. Use the product Cayley atlas.
Let $`N`$ be the stabilizer in $`K`$ of the split diagonal directions
and let $`M`$ be the kernel of its signed action. The quotient $`N/M`$
is the full signed permutation group in type $`B`$ and the even signed
permutation group in type $`D`$.

For $`k\le n`$, write $`Q_k`$ for the signed subset representation.
Its basis is indexed by the $`k`$-element subsets of $`J`$, with
permutations acting on subsets and a sign tuple acting on a basis
vector by the product of its entries over the corresponding subset.
Write $`D_r`$ for the subset deletion map in exterior degree $`r`$.
This map sends a subset to the sum of all its subsets of size $`r-1`$.
When $`2k=n`$, complementation on $`Q_k`$ commutes with the even signed
permutation action and has eigenvalues $`1`$ and $`-1`$.

**Theorem.** Let $`V`$ be a smooth irreducible finite-dimensional complex
representation of $`K`$. Choose a coordinate plane in each orthogonal
factor. Suppose that $`V`$ has level at most two on the paired
rotations of these planes in both relative orientations. In type $`B`$,
also suppose that it has level at most two on a doubled rotation in
one positive coordinate plane. If
$`\mathrm{Hom}_M(V,\mathbb C)\ne 0`$, then the entire $`N/M`$
representation on this space is irreducible and belongs to the
following list.

- In either signature it can be trivial or the inflation of $`\ker D_r`$
  along the permutation projection, with $`1\le r`$ and $`2r\le n`$.
- In type $`B`$ the other labels are $`Q_k`$ with $`0\le k\le n`$.
- In type $`D`$ the other labels are the even signed restrictions of
  $`Q_k`$ with $`2k<n`$ and the two eigenspaces of complementation at $`2k=n`$.

**Proof.** The reference rotation bounds give an irreducible external
tensor decomposition of $`V`$. The spectral alternatives yield either
exterior-power embeddings of both factors or a trivial factor and a
level bound of two on the remaining factor. The doubled positive
rotation excludes the exceptional non-exterior positive factor in
the odd product. Precomposition with the compact tensor equivalence
identifies the entire spherical multiplicity with that of the tensor
product. In the exterior case the fixed-vector calculations, including
the middle Hodge calculation, give the indicated signed subset labels.
With one trivial factor the type $`A`$ comparison gives the trivial or
inflated two-row labels. In the equal product the kernels of the signed
and even signed actions agree, so this comparison uses the same
canonical quotient as the exterior calculation. $`\square`$

**Corollary.** Suppose the ordered base of a finite reduced
crystallographic real root system has the standard type $`B`$ or
type $`D`$ Cartan matrix of the corresponding rank, with $`n\ge 4`$
in type $`D`$. Identify the compact quotient with the root Weyl
group by sending the standard signed simple reflections to the
root reflections in the specified ordering. Under the hypotheses
of the theorem, the full nonzero spherical multiplicity is petite
for this identification.

**Proof.** The based Weyl comparison identifies the
[[node:unitary_shimura.orthogonal_weyl_petiteness|signed subset, deletion, and complement labels]]
as petite for this isomorphism. The trivial action is petite since
no nonzero vector has reflection eigenvalue $`-1`$. The two
sign-exclusion conditions are invariant under representation
equivalence. Apply the theorem. $`\square`$

**Proposition.** In the same based Weyl identification, every
irreducible petite representation of the root Weyl group embeds
in the spherical multiplicity of a smooth irreducible representation
of the standard compact product of level at most two. Here the
level is measured on any family of standard paired and doubled
generators with either overall sign.

**Proof.** [Proposition 9.2](https://doi.org/10.1090/S0894-0347-06-00530-3) gives the trivial, inflated two-row and
signed subset alternatives. In type $`D`$ the two middle-degree
complement eigenspaces occur as subrepresentations of the restriction
of the corresponding signed subset representation. The trivial
representation realizes the trivial label. The two-row construction
uses the negative compact factor. The exterior tensor constructions
realize every signed subset label, including each middle-degree
constituent separately. In these constructions the coordinate Weyl
isomorphism is the one determined by the specified simple reflections.
$`\square`$

**Corollary.** Suppose the standard generator family in the proposition
contains, up to sign, the tangents of the two reference paired rotations
and, in type $`B`$, the tangent of the doubled reference rotation in the
theorem. Then for the same based Weyl isomorphism, each irreducible
petite Weyl representation is a full spherical multiplicity of a
smooth irreducible compact representation of level at most two.
Conversely, every full nonzero spherical multiplicity of such a compact
representation is irreducible and petite.

**Proof.** The level bound on the family implies the reference
bounds because negating a tangent negates all eigenvalues of its
imaginary differential. The theorem and its first corollary apply to
every nonzero multiplicity for this family. The embedding in the
proposition is nonzero. Its target is irreducible, so the embedding
is an isomorphism. Both identifications use the based Weyl isomorphism
determined by the simple reflections. $`\square`$

**Proposition.** Let $`G`$ be a group, $`A`$ a subgroup, and $`K`$ a compact
Lie subgroup such that $`Acap K`$ is finite. Suppose a split orthogonal
matrix comparison identifies $`A`$ with the inverse image of the paired
Cartan matrices and that the upper-right blocks of its image exhaust
the paired diagonal directions. Suppose the restriction to $`K`$ factors
through a surjective local diffeomorphism $`c`$ onto the standard compact
product and that $`ker(c)`$ is central in $`K`$. Measure the level on $`K`$
using a family $`Z`$ of compact generators and on the standard product
using the image family $`dc(Z)`$. If the two conclusions of the preceding
corollary hold in the standard product for $`dc(Z)`$, then they hold for
$`K`$ with the trivial character of $`Acap K`$. The Weyl comparison sends
the coset of each compact normalizer element to the coset of its
projection.

**Proof.** The compact quotient comparison identifies the full
spherical multiplicities for every representation of the standard
product and its pullback. The kernel of $`c`$ maps to the identity matrix
and therefore lies in $`Acap K`$. If an irreducible representation of $`K`$
contains an $`(Acap K)`$-fixed vector, each element of this central kernel
acts trivially by Schur's lemma. The representation therefore descends
smoothly along $`c`$, and the level bound passes to $`dc(Z)`$. The individual
assertion on the standard product now gives irreducibility and petiteness
of the original full multiplicity. Any irreducible constituent of that
multiplicity is isomorphic to it.

Conversely, let an irreducible petite Weyl representation be realized by
a full spherical multiplicity on the standard product. Pull back the
realizing compact representation along $`c`$. Surjectivity preserves
irreducibility, and the level bound on $`dc(Z)`$ gives the bound on $`Z`$.
The multiplicity comparison supplies a nonzero invariant functional for
$`Acap K`$. Averaging over the finite subgroup then supplies a nonzero
fixed vector, so the pullback is a petite compact type. Its full
multiplicity realizes the given Weyl class. $`\square`$

**Corollary.** Suppose a type $`B`$ coordinate base is ordered by
successive differences followed by the final coordinate root.
Suppose that every projected curve is a standard paired or
doubled rotation up to parameter reversal, and that the family
contains both relative orientations on fixed paired planes and
one doubled positive reference plane. Then the spherical
classification and the individual multiplicity assertion above
hold for the tangents of this family, with the Weyl identification
given by the specified root coordinates.

**Proof.** Differentiate the projected curves, including the
three reference curves. A parameter reversal changes the sign
of a tangent. This gives the hypotheses of the type $`B`$
classification. Its Weyl identification and the signed
coordinate identification agree on the successive
transpositions and the final sign change. These are the
simple reflections in the specified base. The two
identifications therefore agree on the Weyl group. $`\square`$

**Corollary.** Let $`G`$ be the original split linear group of type
$`B_n`$, with $`n\geq2`$, equipped with its prescribed split Cartan,
Cartan involution, and normalized compact root curves. Let $`C`$ be
the real identity component and let $`L`$ be the image in $`C`$ of the
compact identity component. Form the compact normalizer quotient
using the split Cartan restricted to $`C`$. There is an isomorphism
from this quotient to the root Weyl group under which the spherical
petite constituent classes are precisely the irreducible petite Weyl
classes. The full spherical multiplicity of every irreducible
spherical petite type of $`L`$ is irreducible and petite.

**Proof.** The original type $`B`$ matrix realization projects $`L`$
onto the standard special orthogonal product. The compact atlas
and the projected curves satisfy the preceding corollary. The
compact intersection with the restricted split Cartan is finite.
The compact projection comparison transports the level and the
entire spherical multiplicity along its normalizer quotient
isomorphism. Composing that isomorphism with the Weyl
identification of the preceding corollary gives both assertions.
$`\square`$

For the original type $`B`$ subgroup the identification in this
corollary sends every prescribed quarter rotation to its root
reflection. The normalizer comparison and the spherical
classification use the same paired split coordinates.

**Corollary.** For the full compact subgroup of the original split
linear group of type $`B_n`$, where $`n\geq2`$, both spherical petite
assertions hold for the prescribed compact root curves. One
identification of its Weyl quotient sends the prescribed quarter
turns to the root reflections and gives the two assertions for
every simple base.

**Proof.** The original component geometry supplies the Cartan
factorization, the restricted normalizer, and signed conjugation
of the prescribed curves. The compact identity image comparison
transports both assertions and preserves the normalizer classes
of the prescribed quarter turns. Independence of the Weyl
petite condition from the simple base gives the assertion for
every base. $`\square`$

**Corollary.** Let $`G`$ be the original split linear group of type
$`B_n`$ with $`n\geq2`$, with the normalized algebraic root family of the
linear pseudospherical criterion. For each pseudospherical character
$`\delta`$ of $`M`$, the set $`\Sigma_W(G,\delta)`$ consists of all
irreducible petite Weyl representations, and the entire multiplicity
of each irreducible petite compact type containing $`\delta`$ is
irreducible and petite. A single identification of the Weyl quotient
sends each prescribed quarter turn to its root reflection and gives
both assertions for every simple base and each $`\delta`$.

**Proof.** Take the Weyl identification of the spherical corollary.
Apply the original character transfer in the
[[node:unitary_shimura.petite_type_sets|petite constituent comparison]]
with the prescribed coroot values at $`-1`$. The transfer gives both
assertions under the same identification. $`\square`$

The earlier Lean edition contains supporting arguments in [`TypeBOriginalFullPetite.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeBOriginalFullPetite.lean#L45), [`TypeBOriginalFullSphericalPetite.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeBOriginalFullSphericalPetite.lean#L46) and [`TypeBOriginalSphericalIdentity.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeBOriginalSphericalIdentity.lean).
