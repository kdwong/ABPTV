---
id: unitary_shimura.type_c_phase_highest_weights
title: Highest weights and irreducibility of type C spherical multiplicities
kind: lemma
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_c_spherical_phase_weights
- unitary_shimura.type_c_phase_weyl_action
- unitary_shimura.highest_weight_lowering
- unitary_shimura.finite_representation_irreducibility
- unitary_shimura.type_c_mixed_exterior_tensor
- unitary_shimura.compact_multiplicity_summands
- unitary_shimura.spherical_central_quotient
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPhaseHighestWeights
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCMatrixHighestWeights
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactPhaseDimension
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactLieComplexification
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactMatrixDifferential
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCActualCompactLieComplexification
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPrescribedPhaseWeights
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCZeroPhaseMultiplicity
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPrescribedWeylReflection
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCOriginalSphericalIdentity
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCOriginalSphericalGraph
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCOriginalFullSphericalPetite
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCOriginalFullPetite
  declarations:
  - Langlands.RealCoveringGroups.typeC_positiveRootShift_violates_phaseLevel
  - Langlands.RealCoveringGroups.typeC_phaseWeight_entries_of_sum_eq_zero
  - Langlands.RealCoveringGroups.typeC_phaseWeight_card_supports_of_sum_eq_zero
  - Langlands.RealCoveringGroups.exists_typeC_highestWeightVector_of_zero_total
  - Langlands.RealCoveringGroups.exists_matrixLieModuleEquiv_of_same_highestWeight
  - Langlands.RealCoveringGroups.exists_typeC_compactRepresentationEquiv_of_same_highestWeight
  - Langlands.RealCoveringGroups.matrix_lie_eq_zero_of_highestWeight_zero
  - Langlands.RealCoveringGroups.typeC_compact_fixed_of_highestWeight_zero
  - Langlands.RealCoveringGroups.typeC_sphericalMultiplicity_irreducible_of_compactFixed
  - Langlands.RealCoveringGroups.typeC_exists_compactHighestWeightVector_of_zero_phaseWeight
  - Langlands.RealCoveringGroups.matrixSingle_lie_of_diagonalWeight
  - Langlands.RealCoveringGroups.typeC_finrank_diagonalWeight_le_one_of_positive_support
  - Langlands.RealCoveringGroups.typeC_finrank_diagonalWeight_le_one_of_negative_support
  - Langlands.RealCoveringGroups.typeC_finrank_phaseWeight_le_one_of_sum_ne_zero
  - Langlands.RealCoveringGroups.typeC_sphericalMultiplicity_irreducible_of_phaseSum_ne_zero
  - Langlands.RealCoveringGroups.exists_complexificationEquiv_of_skewHermitian_matrix_generators
  - Langlands.RealCoveringGroups.typeCConjugateComplexMatrix
  - Langlands.RealCoveringGroups.typeCConjugateComplexMatrix_entry
  - Langlands.RealCoveringGroups.exists_typeC_conjugateComplexLieDifferential
  - Langlands.RealCoveringGroups.typeC_conjugateComplexLieDifferential_skewHermitian
  - Langlands.RealCoveringGroups.exists_typeC_actualCompactLieComplexification
  - Langlands.RealCoveringGroups.typeC_prescribed_sphericalMultiplicity_irreducible_of_phaseSum_ne_zero
  - Langlands.RealCoveringGroups.typeC_sphericalMultiplicity_irreducible_of_zero_phaseWeight
  - Langlands.RealCoveringGroups.typeC_prescribed_sphericalMultiplicity_irreducible
  - Langlands.RealCoveringGroups.exists_typeC_sphericalPetite_eq_WeylPetite_and_individual
  - Langlands.RealCoveringGroups.typeC_prescribed_sphericalMultiplicity_irreducible_of_matrix_exponential
  - Langlands.RealCoveringGroups.exists_typeC_sphericalPetite_eq_WeylPetite_and_individual_of_matrix_exponential
  - Langlands.RealCoveringGroups.exists_typeC_sphericalPetite_of_compactComparison
  - Langlands.RealCoveringGroups.exists_typeCOriginalIdentity_sphericalPetite_with_quarter_turns
  - Langlands.RealCoveringGroups.exists_typeCOriginalFull_sphericalPetite_iff_and_individual
  - Langlands.RealCoveringGroups.exists_typeCOriginalFull_petite_iff_and_individual
verification:
  alignment: pending
---

# Highest weights and irreducibility of type C spherical multiplicities

**Lemma.** Let $m$ be a nonzero integer tuple whose entries are all zero or two. Let $i\ne j$ satisfy $m_i\ge m_j$, and let $w=m+e_i-e_j$, where $e_i$ is the $i$th coordinate vector. Then $w$ fails at least one of the inequalities $|w_k|\le 2$ and $|w_k-w_l|\le 2$.

**Proof.** If $m_i=2$, then $w_i=3$. If $m_i=0$, then $m_j=0$, so $w_j=-1$. Since $m\ne 0$, there is a coordinate $k$ outside $\{i,j\}$ with $m_k=2$. Then $w_k-w_j=3$. $\square$

**Proposition.** Let $V$ be a finite-dimensional irreducible complex module for $\mathfrak{gl}_n(\mathbb C)$. Write $E_{ij}$ for the matrix with a single entry $1$ in row $i$ and column $j$. Assume that every simultaneous integral weight $w$ for the operators $E_{ii}$ satisfies $|w_i|\leq 2$ and $|w_i-w_j|\leq 2$. Then the weight space of any nonzero decreasing tuple with entries in $\{0,2\}$ or $\{0,-2\}$ has dimension at most one.

**Proof.** The relation $[E_{kk},E_{ij}]=(\delta_{ki}-\delta_{kj})E_{ij}$ shows that $E_{ij}$ shifts the weight by $e_i-e_j$. For $i<j$, the lemma excludes the shifted tuple when all entries of the original tuple are nonnegative. In the nonpositive case apply the lemma to $-m$ and exchange $i,j$. Thus the upper triangular subalgebra preserves the line through any nonzero vector $v$ in the given weight space. Choose real numbers $a_1>\cdots>a_n$ and set $H=\sum_i a_iE_{ii}$. The strictly lower triangular subalgebra is spanned by matrix units with negative $\operatorname{ad}(H)$-eigenvalue. The highest-weight line corollary shows that the $H$-eigenspace containing $v$ is $\mathbb C v$, and the given weight space is contained in it. $\square$

**Corollary.** Let $V$ be a smooth irreducible finite-dimensional complex representation of the connected compact symplectic matrix subgroup. Assume the long and short coordinate rotation level bounds. Suppose a complex Lie algebra isomorphism from the actual complexified compact Lie algebra to $\mathfrak{gl}_n(\mathbb C)$ sends the imaginary tangent of the $j$th phase curve to $E_{jj}$. Every bounded even phase space of nonzero total weight has dimension at most one.

**Proof.** The actual differentiated action is irreducible by connectedness. The specified isomorphism transports it to a matrix Lie algebra action. The coordinate bounds imply the inequalities of the proposition on every simultaneous integral weight. Permutations from the compact normalizer carry the given weight space isomorphically to a decreasing weight space. A bounded even tuple of nonzero total weight has nonzero entries of one sign, so the proposition applies to the decreasing tuple. $\square$

If one nonzero bounded even phase space has nonzero total weight, then all nonzero spaces in the spherical decomposition have the same nonzero total. The preceding corollary and the Weyl action on phase spaces therefore imply irreducibility of the spherical multiplicity under the same matrix comparison hypothesis.

**Lemma.** Let $D\colon\mathfrak u\to\mathfrak{gl}_n(\mathbb C)$ be an injective real Lie homomorphism with skew-Hermitian image. Suppose that for every $i$ there is $Z_i$ with $D(Z_i)=-iE_{ii}$, and for every distinct $i,j$ the image contains $E_{ij}-E_{ji}$ and $i(E_{ij}+E_{ji})$. The complex extension of $D$ is an isomorphism and sends $i\otimes Z_i$ to $E_{ii}$.

**Proof.** For $X,Y\in\mathfrak u$, if $D(X)+iD(Y)=0$, taking the conjugate transpose gives $-D(X)+iD(Y)=0$. Thus both images vanish, and injectivity gives $X=Y=0$. The given matrices span all matrix units over $\mathbb C$, so the complex extension is surjective. Its value at $i\otimes Z_i$ is $i(-iE_{ii})=E_{ii}$. $\square$

**Proposition.** Assume that the real matrix entries of the compact symplectic matrix subgroup are smooth and that the coordinate phases and short difference rotations are smooth. The actual complexified compact Lie algebra admits an isomorphism to $\mathfrak{gl}_n(\mathbb C)$ sending the imaginary phase tangent $i\otimes Z_j$ to $E_{jj}$.

**Proof.** Write a real symplectic vector as $(x,y)$ and use the complex coordinate $x-iy$. The resulting faithful complex matrix action is smooth by the entry hypothesis. Its Lie differential $D$ is injective, by the finite-kernel criterion for smooth Lie group homomorphisms. The matrix action sends inverses to conjugate transposes. Differentiating this identity on the exponential curve of any tangent $X$ gives $D(X)^*=-D(X)$. The coordinate phase gives $D(Z_j)=-iE_{jj}$. A short difference rotation in the $i,j$ coordinates has tangent with image $E_{ij}-E_{ji}$. Conjugating its reverse by the $i$th coordinate quarter turn gives a smooth curve with tangent image $i(E_{ij}+E_{ji})$. The preceding lemma now gives the isomorphism. $\square$

**Corollary.** Under the prescribed type $C$ root comparison hypotheses, smooth real entries, and connectedness of the compact matrix subgroup, an irreducible smooth compact representation of level at most two with a nonzero bounded even phase space of nonzero total weight has irreducible spherical multiplicity.

**Proof.** The prescribed long and short rotations supply the smooth coordinate curves and their level bounds. The proposition supplies the isomorphism used in the dimension bound. The scalar phase circle and the compact normalizer action then give irreducibility as above. $\square$

**Lemma.** Let $m$ be an integral tuple satisfying $|m_i|\leq 2$ and $|m_i-m_j|\leq 2$ for all $i,j$. If $\sum_i m_i=0$, then every entry belongs to $\{-1,0,1\}$ and the numbers of entries equal to $1$ and $-1$ coincide.

**Proof.** If an entry equals $2$, every entry is nonnegative, and the sum is at least $2$. If an entry equals $-2$, apply the preceding argument to $-m$. The absolute-value bound now gives the three possible entries. The sum is the number of entries equal to $1$ minus the number equal to $-1$. $\square$

**Proposition.** Let $V$ be an irreducible smooth compact type $C$ representation satisfying the coordinate level bounds. Suppose that $V$ contains a nonzero vector of zero phase weight and that the complexified compact Lie algebra is identified with $\mathfrak{gl}_n(\mathbb C)$ as above. Then $V$ has a highest-weight vector of weight $(1^k,0^{n-2k},(-1)^k)$ for some $0\leq 2k\leq n$.

**Proof.** The scalar phase circle forces total weight zero on all occurring integral phase weights. Choose strictly decreasing real numbers $a_i$ and maximize $\sum_i a_i m_i$ among these weights. The coordinate bounds make this set finite, and the zero phase weight ensures that it is nonempty. If a matrix unit $E_{ij}$ for $i<j$ acts nontrivially on a vector at the maximum, the resulting weight raises the sum by $a_i-a_j$, a contradiction. For each pair $i<j$, the matrices $E_{ii}-E_{jj}$, $E_{ij}$, and $E_{ji}$ form an $\mathfrak{sl}_2$ triple. The primitive-vector theorem for this triple gives $m_i-m_j\geq0$. The preceding lemma then gives the displayed form. $\square$

For irreducible $\mathfrak{gl}_n(\mathbb C)$-modules, two highest-weight vectors with the same diagonal weight determine isomorphic modules. Indeed, their upper triangular actions agree on the two lines, and a strictly decreasing real diagonal gives a grading element to which the [[node:unitary_shimura.highest_weight_lowering|highest-weight uniqueness proposition]] applies.

For smooth irreducible representations of the connected compact subgroup, a highest-weight isomorphism for the transported complexified actions also intertwines the real orbit differentials. The group intertwining theorem therefore gives an equivalence of the original compact representations. If the highest weight is zero, the primitive-vector theorem for each matrix $mathfrak{sl}_2$ triple shows that the negative matrix units also annihilate the vector. All matrix units annihilate it, so it is fixed by the connected compact group. Its line is then the whole irreducible representation, and its spherical multiplicity is irreducible.

**Proposition.** Let $V$ be a smooth irreducible representation of the connected compact symplectic matrix subgroup, with smooth matrix entries on the subgroup. Assume the coordinate level bounds and the complexified Lie algebra identification above. If $V$ has a nonzero vector of zero phase weight, its spherical multiplicity is irreducible.

**Proof.** The highest-weight calculation gives weight $(1^k,0^{n-2k},(-1)^k)$ with $2k\leq n$. The preceding argument gives the conclusion for $k=0$. For $k>0$, the mixed exterior contraction kernel contains an irreducible smooth compact subrepresentation with a highest-weight vector of the same weight. Highest-weight uniqueness identifies this subrepresentation with $V$. Restriction of spherical functionals from the contraction kernel to $V$ is a surjective Weyl intertwiner, since compact complete reducibility provides an equivariant projection onto $V$. The zero phase vector is Cartan-fixed. Averaging over the finite compact Cartan intersection shows that the spherical multiplicity of $V$ is nonzero. The spherical multiplicity of the contraction kernel is irreducible by the mixed exterior tensor calculation. Its nonzero quotient is therefore irreducible. $\square$

**Corollary.** Under the prescribed diagonal type $C$ root comparison hypotheses, suppose the compact matrix subgroup is connected and compact and its real matrix entries are smooth. Every irreducible smooth representation of level at most two with nonzero compact Cartan fixed space has irreducible spherical multiplicity. In positive rank, for the Weyl group identification and root base of the prescribed rotation comparison, each such multiplicity is petite.

**Proof.** The phase decomposition of a nonzero fixed space has a nonzero summand. If its total phase weight is nonzero, the preceding nonzero-total result applies. Otherwise the bounds on even phase weights force every coordinate to vanish, and the proposition applies. The irreducible spherical multiplicity is a constituent of itself by the identity intertwiner. The equality of spherical petite constituents with the irreducible petite Weyl classes for the prescribed rotations therefore proves petiteness. $\square$

**Proposition.** Suppose the original compact subgroup in the real
identity component and the orthogonal symplectic subgroup are
images of a common compact subgroup under the hypotheses of the
[[node:unitary_shimura.spherical_central_quotient|central image comparison]].
For each root $\alpha$, suppose a based smooth curve in the common
subgroup projects to the original normalized rotation and to the
matrix curve $t\mapsto\exp(t\,dZ_\alpha)$, where $Z_\alpha$ is the
original normalized root generator and $d$ is the compatible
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
reflection. $\square$
