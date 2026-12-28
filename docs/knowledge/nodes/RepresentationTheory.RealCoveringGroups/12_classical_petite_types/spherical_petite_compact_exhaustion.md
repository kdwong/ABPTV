---
id: unitary_shimura.spherical_petite_compact_exhaustion
title: Exhaustion of the four spherical petite compact families
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.petite_type_sets
- unitary_shimura.orthogonal_exterior_weights
- unitary_shimura.type_c_symplectic_petite_table
- unitary_shimura.type_d_middle_exterior_tensor
- unitary_shimura.type_b_petite_table
- unitary_shimura.spherical_central_quotient
- unitary_shimura.spherical_unitarity_detection
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 12, Lemmas 12.1, 12.4, 12.7, and 12.9; Theorem 13.23
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteFamilyExhaustion
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactPetiteExhaustion
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAPairedCompactExhaustion
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACayleyCompactExhaustion
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticPetiteExhaustion
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDCompactExteriorExhaustion
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBCompactExteriorExhaustion
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactTableExhaustion
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRankOnePetiteExhaustion
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalPetiteDetection
  declarations:
  - Langlands.RealCoveringGroups.normalized_form_nonnegative_on_trivial_isotypic
  - Langlands.RealCoveringGroups.spherical_unitarizable_iff_of_petite_exhaustion
  - Langlands.RealCoveringGroups.typeA_sphericalCompact_exhaustion_of_isotropic_comparison
  - Langlands.RealCoveringGroups.typeA_sphericalCompact_exhaustion_of_pairedPlaneRotations
  - Langlands.RealCoveringGroups.typeAOrthogonalCompact_exhaustion_of_reference_bound
  - Langlands.RealCoveringGroups.symplectic_spherical_petite_highestWeight_exhaustion
  - Langlands.RealCoveringGroups.symplectic_petite_nonnegative_of_table_exhaustion
  - Langlands.RealCoveringGroups.lemma12_4_proved_with_theorem13_23
  - Langlands.RealCoveringGroups.typeD_compactEquiv_table_of_exteriorEmbeddings
  - Langlands.RealCoveringGroups.typeB_compactEquiv_table_of_exteriorEmbeddings
  - Langlands.RealCoveringGroups.typeB_compactTable_exhaustion_of_referenceRotationBounds
  - Langlands.RealCoveringGroups.typeD_compactTable_exhaustion_of_referenceRotationBounds
  - Langlands.RealCoveringGroups.typeB_rankOne_compactTable_exhaustion
  - Langlands.RealCoveringGroups.lemma12_7_proved_with_theorem13_23
  - Langlands.RealCoveringGroups.lemma12_9_proved_with_theorem13_23
  - Langlands.RealCoveringGroups.lemma12_9_rankOne_proved_with_theorem13_23
  - Langlands.RealCoveringGroups.lemma12_1_proved_with_theorem13_23
verification:
  alignment: aligned
---

# Exhaustion of the four spherical petite compact families

Let $`G`$ be one of the groups in Lemmas 12.1, 12.4, 12.7, and 12.9,
let $`K`$ be the specified maximal compact subgroup, and let $`M=K\cap A`$
for the specified split Cartan subgroup $`A`$. A spherical petite
$`K`$-type is an irreducible petite $`K`$-representation with a nonzero
$`M`$-fixed vector. Write $`\Sigma_K(G,1)`$ for its set of isomorphism classes,
as in [[node:unitary_shimura.petite_type_sets|Definition 10.7]]. Let $`\mathcal C`$ be the family displayed in the
corresponding lemma, including every indicated middle-degree choice.

**Theorem.** For each of the four groups,

$$
\Sigma_K(G,1)=\mathcal C\cup\lbrace\mathbf1\rbrace.
$$

Consequently, assuming [[node:unitary_shimura.spherical_unitarity_detection|Theorem 13.23]], the displayed family detects
spherical unitarity. The trivial type is petite: every compact root
generator acts on it by zero.

**Proof.** The previously proved compact calculations show that every
member of $`\mathcal C`$ is petite and spherical. We prove the converse.
All identifications below are identifications of compact representations.

For $`G=\mathrm{SL}(n,\mathbb R)`$, the level bound and the
orthogonal highest-weight realization embed a spherical petite compact
representation into a tensor product of two exterior powers. Invariance
under the determinant-one diagonal signs forces their degrees to agree.
The image of a highest-weight vector is a nonzero multiple of the square
of an isotropic exterior vector. Its irreducible compact span is therefore
the given compact representation. Degree zero gives $`\mathbf1`$; positive
degree gives the weights in [[node:unitary_shimura.orthogonal_exterior_weights|Lemma 12.1]]. The two possible last-coordinate
signs are retained in middle degree.

For $`G=\mathrm{Sp}(2n,\mathbb R)`$, identify $`K`$ with $`U(n)`$.
The phase and difference rotations give, for every torus weight
$`(m_1,\ldots,m_n)`$,

$$
|m_i|\leq2,\qquad |m_i-m_j|\leq2.
$$

A nonzero $`M`$-fixed vector has an even torus weight. If its total weight
is nonzero, ordering its coordinates and applying the positive-root
weight bounds gives a highest-weight vector with coordinates $`0,2`$, or
with coordinates $`0,-2`$. If the total weight is zero, the highest weight
has entries in $`\lbrace-1,0,1\rbrace`$, with equally many entries $`1`$ and $`-1`$.
These are precisely the three rows of [[node:unitary_shimura.type_c_symplectic_petite_table|Lemma 12.4]]. Degree zero includes
$`\mathbf1`$.

For the equal orthogonal product, use both orientations of a paired
compact root rotation. The irreducible compact representation is an
external tensor product. The two bounds imply that either both factors
have level at most one, or one factor is trivial and the other has level
at most two. A factor of level at most one embeds into an exterior power.
In the two-factor case, the diagonal signs force the exterior degrees
to agree. Away from middle degree, the exterior tensor is irreducible;
in middle degree, the two factorwise Hodge operators select the indicated
constituents. The embeddings into these irreducible targets are
isomorphisms. When one factor is trivial, the preceding special-linear
calculation classifies the other factor. This gives exactly Table 4,
including $`\mathbf1`$.

For the odd orthogonal product, the doubled rotation in the larger
factor forces that factor to have level at most one. The paired bounds
then give either two exterior factors, or a trivial larger factor and
a level-two smaller factor. In the exterior case, the diagonal signs
force the degrees to be $`k,k`$ or $`k+1,k`$. The middle exterior power splits
by the Hodge operator in the even-dimensional factor, and both choices
are retained. The remaining one-factor case is the special-linear
calculation. In rank one, $`\mathrm{SO}(1)`$ is trivial and the doubled
rotation bound leaves the trivial representation and the two middle
exterior characters. Thus [[node:unitary_shimura.type_b_petite_table|Lemma 12.9]] gives the complete family in every
rank under consideration.

The original-group comparisons preserve the compact Cartan, normalized
root rotations, and level bounds. A spherical irreducible compact type
descends through a central compact quotient whose kernel lies in $`M`$;
the proved spherical descent and compact comparisons therefore preserve
these identifications on the supplied original realizations.

Finally, the invariant Hermitian form is normalized to be positive on
the spherical line, so its restriction to the trivial isotypic subspace
is nonnegative. The equality of compact families identifies
nonnegativity on the displayed types together with $`\mathbf1`$ with
nonnegativity on the full spherical petite family. [[node:unitary_shimura.spherical_unitarity_detection|Theorem 13.23]] gives
unitarizability. Conversely, spherical uniqueness identifies the
normalized form of a unitarizable irreducible spherical module with a
positive definite form. This proves all four detection assertions.
$`\square`$

[[node:unitary_shimura.spherical_unitarity_detection|Theorem 13.23]] is the only admitted result used in these detection
deductions. Theorems 13.10 and (13.12) are not required for this direct
argument. The statements use the parameter domain of [[node:unitary_shimura.spherical_unitarity_detection|Theorem 13.23]];
no real-parameter restriction is introduced by the compact exhaustion.

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/12_classical_petite_types/spherical_petite_compact_exhaustion.md) includes supplementary proofs for this entry.
