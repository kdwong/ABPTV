---
id: unitary_shimura.type_c_spherical_multiplicity_from_table
title: Spherical irreducibility from the symplectic compact table
kind: proposition
status: formalized
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_c_phase_highest_weights
- unitary_shimura.type_c_symplectic_petite_table
- unitary_shimura.type_c_spherical_highest_weight_exhaustion
- unitary_shimura.spherical_central_quotient
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCZeroPhaseMultiplicity
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPrescribedPhaseWeights
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPrescribedWeylReflection
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCReferenceSphericalPetite
  declarations:
  - Langlands.RealCoveringGroups.typeC_sphericalMultiplicity_irreducible_of_spherical_phase_bounds
  - Langlands.RealCoveringGroups.typeC_prescribed_sphericalMultiplicity_irreducible
  - Langlands.RealCoveringGroups.exists_typeC_sphericalPetite_eq_WeylPetite_and_individual
  - Langlands.RealCoveringGroups.typeC_prescribed_sphericalMultiplicity_irreducible_of_matrix_exponential
  - Langlands.RealCoveringGroups.exists_typeC_sphericalPetite_eq_WeylPetite_and_individual_of_matrix_exponential
  - Langlands.RealCoveringGroups.exists_typeC_sphericalPetite_of_compactComparison
verification:
  lean: pending
  mathematical: pending
  alignment: pending
---

# Spherical irreducibility from the symplectic compact table

Let $`n`$ be a nonnegative integer. Put
$`K=\mathrm{Sp}(2n,\mathbb R)\cap\mathrm{O}(2n)`$,
let $`A`$ be the diagonal symplectic subgroup, and put $`M=A\cap K`$.
Write $`\beta_i`$ for the rotation of the $`i`$th symplectic coordinate
plane and $`Z_i`$ for its tangent at the identity. Assume that the chosen
Lie group structure on $`K`$ is connected and compact, that its real
matrix entries are smooth, and that the coordinate phases and short
difference rotations are smooth. Fix a complex Lie algebra isomorphism
$`e:\mathfrak k_{\mathbb C}\longrightarrow\mathfrak{gl}_n(\mathbb C)`$
sending $`i\otimes Z_i`$ to $`E_{ii}`$. For a representation $`V`$, its
spherical multiplicity is $`\mathrm{Hom}_M(V,\mathbb C)`$ with
the contragredient action of $`N_K(A)/M`$.

**Proposition.** Let $`V`$ be a smooth irreducible finite-dimensional
complex representation of $`K`$. Assume that the imaginary differentials
of the coordinate phases and of the short difference rotations have
all eigenvalues of absolute value at most two. If $`V^M\ne0`$, then
the spherical multiplicity of $`V`$ is irreducible.

**Proof.** Averaging over the finite group $`M`$ gives a nonzero invariant
functional on $`V`$ from a nonzero vector in $`V^M`$. The existing
highest-weight exhaustion therefore gives a highest weight of one of
the forms

$$
(2^k,0^{n-k}),\qquad (0^{n-k},(-2)^k),\qquad
(1^k,0^{n-2k},(-1)^k).
$$

Here $`0\leq k\leq n`$ in the first two cases and $`0\leq2k\leq n`$
in the third case. Choose the corresponding representation in the
[[node:unitary_shimura.type_c_symplectic_petite_table|compact table]].
Highest-weight uniqueness gives an equivalence of the original compact
representations. The induced equivalence on spherical multiplicities
respects the full normalizer quotient action. The first two cases have
irreducible signed-subset multiplicity. The positive-degree third case
has irreducible inflated two-row multiplicity, because the quotient
map to the symmetric group is surjective. For $`k=0`$ the multiplicity
is the trivial one-dimensional representation. This proves the
proposition. $`\square`$

**Corollary.** Under the prescribed diagonal type $`C`$ root comparison
hypotheses and the connectedness, compactness, and smoothness hypotheses
above, every irreducible smooth compact representation of level at most
two with nonzero compact Cartan fixed space has irreducible spherical
multiplicity. In positive rank, the prescribed Weyl identification and
root base make this multiplicity petite.

**Proof.** The prescribed long and short rotations supply the coordinate
level bounds. The preceding proposition proves irreducibility. The
multiplicity is a constituent of itself by the identity intertwiner;
the existing comparison of spherical petite constituents with petite
Weyl classes proves the remaining assertion. $`\square`$

**Proposition.** Suppose the original compact subgroup in the real
identity component and the orthogonal symplectic subgroup are
images of a common compact subgroup under the hypotheses of the
[[node:unitary_shimura.spherical_central_quotient|central image comparison]].
For each root $`\alpha`$, suppose a based smooth curve in the common
subgroup projects to the original normalized rotation and to the
matrix curve $`t\mapsto\exp(t\thinspace dZ_\alpha)`$, where $`Z_\alpha`$ is the
original normalized root generator and $`d`$ is the compatible
symplectic Lie algebra isomorphism. Then both spherical petite
assertions hold for the original compact subgroup in the real
identity component, and the quotient identification sends each
prescribed quarter turn to its root reflection.

**Proof.** Apply the matrix classification to the projected curves.
The two image generators are the images under the differentials of
the generators of the common curves. The central image comparison
therefore transfers the two assertions. In the common compact subgroup,
the quarter point belongs to the inverse image of the matrix Cartan
normalizer. This inverse image is the normalizer of the common
Cartan inverse image, so the point projects to the original compact
normalizer as well. The quotient isomorphism equates the classes of
these two projections and hence preserves the prescribed root
reflection. $`\square`$

The earlier Lean edition contains supporting arguments in [`TypeCOriginalFullPetite.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeCOriginalFullPetite.lean#L45), [`TypeCOriginalFullSphericalPetite.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeCOriginalFullSphericalPetite.lean#L46) and [`TypeCOriginalSphericalGraph.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeCOriginalSphericalGraph.lean#L52).
