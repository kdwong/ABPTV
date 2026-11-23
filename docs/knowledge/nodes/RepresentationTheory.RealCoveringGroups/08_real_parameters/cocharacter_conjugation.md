---
id: unitary_shimura.cocharacter_conjugation
title: Cocharacter Conjugation on the Weight Filtration
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.root_endpoint_and_weyl_comparisons
  - unitary_shimura.compact_rotation_generation
  - tori.cocharacter_real_points
  - tori.general_linear_weight_cocharacter
  - affine_group_schemes.closed_normal_subgroups
  - affine_group_schemes.comodule_definition
  - reductive_groups.unipotent_radical_definition
  - unitary_shimura.algebraic_imaginary_centralizer
  - unitary_shimura.imaginary_parameter_centralizer
  - unitary_shimura.imaginary_levi_cartan
lean:
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterConjugation
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltration
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationAlgebraPoints
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationScheme
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterPolynomialPowers
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationAlgebraAction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationSubgroup
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationKernel
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationCoordinateAction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationKernelGeometry
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationExponential
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationSolvability
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.GradedBialgebraFixedVectors
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.UnipotentPolynomialPowers
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryParameterSpecialization
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.UnipotentMorphisms
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryParameterPositiveRoots
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.DiagonalCartanWeights
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.DiagonalSpecializationLieAlgebra
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecializationKernelLieAlgebra
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecializationGroupComparison
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OppositeSpecializationProduct
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OppositeSpecializationDominance
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.DiagonalCartanCentralizer
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanExponentialCentralizer
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanCentralizerGeometry
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.RegularCartanFiltration
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.StandardRootSubgroups
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicImaginaryCentralizer
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanExponentialDeterminant
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.GlobalCoordinateHaar
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.UnipotentRealExponential
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitExtensionModular
  declarations:
    - Langlands.RealCoveringGroups.modularCharacter_eq_mul_of_split
    - Langlands.RealCoveringGroups.continuous_mulEquivHaarChar_of_family
    - Langlands.RealCoveringGroups.modularCharacter_eq_haarChar_mul_of_split
    - Langlands.RealCoveringGroups.modularCharacter_eq_haarChar_of_inner
    - Langlands.RealCoveringGroups.continuous_modularCharacter
    - Langlands.RealCoveringGroups.modularCharacter_eq_one_of_conjugate_inv
    - Langlands.RealCoveringGroups.modularCharacter_eq_one_of_commutes_near_one
    - Langlands.RealCoveringGroups.exists_specializationKernel_realPointsHomeomorph
    - Langlands.RealCoveringGroups.exists_conjugation_restriction_of_normal
    - Langlands.RealCoveringGroups.exists_smooth_conjugation_realPoints_of_normal
    - Langlands.RealCoveringGroups.exists_mulEquivHaarChar_conjugation_eq_exp_sum_roots
    - Langlands.RealCoveringGroups.exists_cartanExp_lift_of_imaginaryParameterCentralizer
    - Langlands.RealCoveringGroups.exists_imaginaryParameterLevi_conjugation_haarChar
    - Langlands.RealCoveringGroups.exists_imaginaryParameterLevi_modularCharacter
    - Langlands.RealCoveringGroups.adjoint_mem_range_realPointDifferential_of_normal
    - Langlands.RealCoveringGroups.imaginaryParameterSpecialization_differential_eq_zero
    - Langlands.RealCoveringGroups.tangentPoint_eq_one_of_zero_realDifferential
    - Langlands.RealCoveringGroups.unipotent_morphism_eq_zero_of_zero_realDifferential
    - Langlands.RealCoveringGroups.imaginaryParameterSpecialization_isUnipotentRadical
    - Langlands.RealCoveringGroups.exists_cocharacterFiltration_imaginaryParameterRadical
    - Langlands.RealCoveringGroups.root_imaginaryParameterElement_pos_iff
    - Langlands.RealCoveringGroups.strictWeightRaising_eq_iSup_positiveRootSpace
    - Langlands.RealCoveringGroups.matrix_weight_sub_eq_of_mem_rootSpace
    - Langlands.RealCoveringGroups.strictWeightRaising_eq_iSup_positiveRootSpace_of_diagonal
    - Langlands.RealCoveringGroups.specializationKernel_realDifferential_range_eq_positiveRootSpaces_of_diagonal
    - Langlands.RealCoveringGroups.filtration_realDifferential_range_eq_cartan_sup_positiveRootSpaces
    - Langlands.RealCoveringGroups.det_eq_prod_of_rootSpace_scalars
    - Langlands.RealCoveringGroups.mem_specializationKernel_realDifferential_range_iff
    - Langlands.RealCoveringGroups.specializationKernel_realDifferential_range_eq_iSup_positiveRootSpace
    - Langlands.RealCoveringGroups.mem_equalizer_realDifferential_range_iff
    - Langlands.RealCoveringGroups.algebraicCentralizer_realDifferential_range_eq_imaginaryParameterCentralizer
    - Langlands.RealCoveringGroups.specialization_realDifferential_range_eq_sup
    - Langlands.RealCoveringGroups.imaginaryParameterFiltration_realDifferential_range_eq_nonnegRoots
    - Langlands.RealCoveringGroups.imaginaryParameter_coroot_nonneg_iff_positive_or_vanishing_span
    - Langlands.RealCoveringGroups.subgroupScheme_le_of_realDifferential_range_le
    - Langlands.RealCoveringGroups.subgroupScheme_eq_of_realDifferential_range_eq
    - Langlands.RealCoveringGroups.algebraicRealPointCentralizer_smooth_of_diagonal
    - Langlands.RealCoveringGroups.algebraicRealPointCentralizer_exp_smooth_of_splitTorus
    - Langlands.RealCoveringGroups.algebraicCentralizer_imaginaryParameter_smooth
    - Langlands.RealCoveringGroups.specialization_smooth
    - Langlands.RealCoveringGroups.cocharacterFiltration_smooth_of_exponentialCentralizerSplitting
    - Langlands.RealCoveringGroups.specialization_smooth_and_geometricallyConnected
    - Langlands.RealCoveringGroups.disjoint_oppositeSpecializationKernel_filtration_points
    - Langlands.RealCoveringGroups.universallyInjective_subgroupMultiplication_of_disjoint
    - Langlands.RealCoveringGroups.universallyInjective_oppositeSpecializationKernel_mul_filtration
    - Langlands.RealCoveringGroups.irreducibleSpace_of_dominant_injective_subgroup_multiplication
    - Langlands.RealCoveringGroups.isDominant_scalarExtension_subgroupMultiplication_of_differential_sup_eq_top
    - Langlands.RealCoveringGroups.isDominant_scalarExtension_oppositeSpecializationProduct
    - Langlands.RealCoveringGroups.irreducibleSpace_scalarExtension_of_dominant_universallyInjective_subgroupProduct
    - Langlands.RealCoveringGroups.geometricallyConnected_of_connected_algClosed_scalarExtension
    - Langlands.RealCoveringGroups.algebraicCentralizer_imaginaryParameter_geometricallyConnected
    - Langlands.RealCoveringGroups.algebraicRealPointCentralizer_exp_eq_splitTorus_of_regular
    - Langlands.RealCoveringGroups.lie_eq_smul_of_mem_rootSpace_of_diagonal
    - Langlands.RealCoveringGroups.ker_toEnd_eq_cartan_of_regular_of_diagonal
    - Langlands.RealCoveringGroups.algebraicCentralizer_exp_realDifferential_range_eq_ker_toEnd
    - Langlands.RealCoveringGroups.isDominant_scalarExtension_oppositeSpecializationProduct_of_diagonal
    - Langlands.RealCoveringGroups.algebraicCentralizer_exp_geometricallyConnected_of_splitCartan
    - Langlands.RealCoveringGroups.algebraicRealPointCentralizer_exp_eq_splitTorus_of_regular_roots
    - Langlands.RealCoveringGroups.centralizer_splitCartan_exponentials_eq_splitTorus
    - Langlands.RealCoveringGroups.centralizer_exponentialSubgroup_eq_comap_original_splitTorus
    - Langlands.RealCoveringGroups.exists_regularCartan_filtration_splitTorus_projection
    - Langlands.RealCoveringGroups.isSolvable_cocharacterFiltration_points_of_splitTorus_specialization
    - Langlands.RealCoveringGroups.subgroupScheme_le_of_open_realPoints_subset
    - Langlands.RealCoveringGroups.subgroupScheme_le_of_spanning_exponentialLines
    - Langlands.RealCoveringGroups.IsRootGeneratedSubgroup
    - Langlands.RealCoveringGroups.isRootGeneratedSubgroup_of_rootSpace_differential_range
    - Langlands.RealCoveringGroups.exists_imaginaryParameter_standardRootSubgroups
    - Langlands.RealCoveringGroups.lieAdjoint_lieGroupExp_eq_exp_smul_of_lie_eq_smul
    - Langlands.RealCoveringGroups.exists_det_adjoint_cartanExp_eq_exp_sum_roots
    - Langlands.RealCoveringGroups.generalLinear_realPoint_powerCurve_eq_exp
    - Langlands.RealCoveringGroups.exists_smooth_logarithm_of_unipotent
    - Langlands.RealCoveringGroups.simplyConnectedSpace_realPoints_of_unipotent
    - Langlands.RealCoveringGroups.exists_haar_with_linearized_automorphism_scaling
    - Langlands.RealCoveringGroups.exists_haar_unipotent_automorphism_scaling
    - Langlands.RealCoveringGroups.unipotent_mulEquivHaarChar_eq_abs_det
    - Langlands.RealCoveringGroups.cocharacterConjugationPolynomial
    - Langlands.RealCoveringGroups.cocharacterMatrixStabilizer
    - Langlands.RealCoveringGroups.cocharacterConjugationFamily
    - Langlands.RealCoveringGroups.cocharacterConjugationFamily_eval_unit
    - Langlands.RealCoveringGroups.cocharacterConjugationFamily_eval_zero
    - Langlands.RealCoveringGroups.cocharacterFiltrationStabilizer
    - Langlands.RealCoveringGroups.exists_cocharacterFiltrationConjugationCurve
    - Langlands.RealCoveringGroups.exists_cocharacterFiltrationRetraction
    - Langlands.RealCoveringGroups.cocharacterFiltrationAlgebraPoints
    - Langlands.RealCoveringGroups.cocharacterFiltrationAlgebraPointsMap
    - Langlands.RealCoveringGroups.cocharacterFiltrationAlgebraRetraction_natural
    - Langlands.RealCoveringGroups.exists_cocharacterFiltrationAlgebraAction
    - Langlands.RealCoveringGroups.cocharacterFiltrationAlgebraAction_natural
    - Langlands.RealCoveringGroups.exists_cocharacterFiltrationAlgebraConjugationCurve
    - Langlands.RealCoveringGroups.exists_cocharacterFiltrationAlgebraConjugationCurve_with_matrix
    - Langlands.RealCoveringGroups.mem_cocharacterFiltrationAlgebraPoints_iff_exists_extension
    - Langlands.RealCoveringGroups.exists_cocharacterFiltrationAlgebraRetraction
    - Langlands.RealCoveringGroups.exists_closedSubgroup_cocharacterFiltration
    - Langlands.RealCoveringGroups.cocharacterFiltrationScheme_eq_of_same_cocharacter
    - Langlands.RealCoveringGroups.exists_cocharacterFiltrationSchemeRetraction
    - Langlands.RealCoveringGroups.cocharacterFiltrationScheme_specializationKernel
    - Langlands.RealCoveringGroups.exists_specializationKernel_conjugationCurve
    - Langlands.RealCoveringGroups.exists_specializationKernel_algebraAction
    - Langlands.RealCoveringGroups.specializationKernel_algebraAction_natural
    - Langlands.RealCoveringGroups.exists_specializationKernel_coordinateAction
    - Langlands.RealCoveringGroups.exists_fixed_of_homogeneousBasis
    - Langlands.RealCoveringGroups.specializationKernel_isUnipotentAlgebraicGroup
    - Langlands.RealCoveringGroups.specializationKernel_geometricallyConnected
    - Langlands.RealCoveringGroups.isNilpotent_matrix_sub_one_of_weight_le
    - Langlands.RealCoveringGroups.exists_unipotentPolynomialPowers
    - Langlands.RealCoveringGroups.unipotentMatrixLog
    - Langlands.RealCoveringGroups.exists_unipotentPolynomialPowers_with_logarithm
    - Langlands.RealCoveringGroups.matrixPolynomial_derivative_of_eps_add
    - Langlands.RealCoveringGroups.exists_matrixPolynomial_exp_of_derivative
    - Langlands.RealCoveringGroups.polynomial_eq_zero_of_aeval_squareZeroSums
    - Langlands.RealCoveringGroups.exists_affineFactor_of_polynomial_squareZeroPoints
    - Langlands.RealCoveringGroups.exists_matrixPolynomial_exp
    - Langlands.RealCoveringGroups.matrixPolynomial_exp_derivative
    - Langlands.RealCoveringGroups.matrixPolynomial_eval_add_squareZero
    - Langlands.RealCoveringGroups.exists_polynomialExp_of_nilpotentTangent
    - Langlands.RealCoveringGroups.exists_specializationKernel_tangentExponential
    - Langlands.RealCoveringGroups.polynomial_aeval_eps_eq_coeff
    - Langlands.RealCoveringGroups.matrixPolynomial_eq_of_derivative
    - Langlands.RealCoveringGroups.matrixPolynomial_eval_add
    - Langlands.RealCoveringGroups.existsUnique_point_of_nilpotentTangent
    - Langlands.RealCoveringGroups.existsUnique_specializationKernel_point_of_tangent
    - Langlands.RealCoveringGroups.specializationKernel_smooth
    - Langlands.RealCoveringGroups.specializationKernel_isSmoothConnectedNormalUnipotentSubgroup
    - Langlands.RealCoveringGroups.exists_polynomialPowerCurve_matrixExp
    - Langlands.RealCoveringGroups.exists_polynomialPowers_of_unipotentPoint
    - Langlands.RealCoveringGroups.exists_polynomialPowers_of_unipotentPoint_with_logarithm
    - Langlands.RealCoveringGroups.affinePolynomialCurve_ext_of_natPoints
    - Langlands.RealCoveringGroups.polynomialPowers_eval_add
    - Langlands.RealCoveringGroups.polynomialPowers_eval_add_after_baseChange
    - Langlands.RealCoveringGroups.exists_specializationKernel_polynomialPowers
    - Langlands.RealCoveringGroups.exists_specializationKernel_productIso
    - Langlands.RealCoveringGroups.exists_cocharacterFiltrationCentralizerSplitting
    - Langlands.RealCoveringGroups.exists_cocharacterFiltration_exponentialCentralizerSplitting
    - Langlands.RealCoveringGroups.exists_cocharacterFiltration_exponentialCentralizerProduct
    - Langlands.RealCoveringGroups.exists_cocharacterFiltration_rootCurve_iff
    - Langlands.RealCoveringGroups.exists_cocharacterFiltration_specializationKernel_rootCurve_iff
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 8, standard parabolic preceding equation (8.2)
---

# Cocharacter Conjugation on the Weight Filtration

**Supplementary results.** The additional analytic assertions on this page are used in independent comparisons of parabolic induction. Their original proofs are identified in the [reference edition](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/cocharacter_conjugation.md).


Let \(B\) be a commutative ring, let \(I\) be a finite set, and fix integers
\(m_i\) for \(i\in I\). The weight filtration of \(B^I\) consists of the
submodules spanned by the basis vectors of weight at least \(r\), for
\(r\in\mathbb Z\). Its stabilizer in \(\mathrm{GL}_I(B)\) consists of the
invertible matrices \(M\) satisfying \(M_{ij}=0\) whenever \(m_i<m_j\).
Write \(D(u)=\operatorname{diag}(u^{m_i})\) for \(u\in B^\times\).

**Proposition (conjugation and specialization).** For every commutative ring $B$ and every invertible weight-filtration-preserving matrix $M$ over $B$, there is an invertible polynomial matrix $\mathcal C_M(T)$ whose value at each $u\in B^\times$ is $D(u)MD(u)^{-1}$. The assignment is multiplicative, and $\mathcal C_M(0)$ retains exactly the equal-weight blocks.

**Proof.** Set $(\mathcal C_M)_{ij}=M_{ij}T^{m_i-m_j}$ for $m_i\ge m_j$ and zero otherwise. A nonzero summand $M_{ik}N_{kj}$ has $m_i\ge m_k\ge m_j$, so the exponents add and $\mathcal C_{MN}=\mathcal C_M\mathcal C_N$. The inverse of an invertible block triangular matrix is block triangular. Thus $\mathcal C_{M^{-1}}$ is the inverse of $\mathcal C_M$. Evaluation gives both asserted formulas. $\square$

**Proposition (the weight-filtration subgroup).** Let $G$ be an affine real algebraic group, $f:G\to\mathrm{GL}_{I,\mathbb R}$ a representation, and $P_f(B)$ the subgroup of points preserving the weight filtration over a commutative real algebra $B$. This functor is represented by a closed subgroup scheme $P_f$ of $G$.

Suppose further that $f$ is a closed immersion and $c:\mathbb G_m\to G$ a cocharacter with $f(c(u))=D(u)$ at every real unit. Then $g\in G(B)$ belongs to $P_f(B)$ precisely when $t\mapsto c_B(t)g c_B(t)^{-1}$ extends to $\mathbb A^1_B$. Its unique extension has matrix $\mathcal C_{f(g)}(T)$. The value at zero defines an idempotent group endomorphism $r$ of $P_f$, functorial in $B$. Its image consists exactly of the block-diagonal points, which it fixes. In particular these assertions apply over $\mathbb R$, and $P_f$ depends only on $c$.

**Proof.** The entries $f(g)_{ij}$ for $m_i<m_j$ cut out a closed subscheme, and its functor of points is closed under products and inverses by block triangularity. In the faithful diagonal realization the conjugation entries are $f(g)_{ij}T^{m_i-m_j}$ in $B[T,T^{-1}]$. Indeed, the formula on real units identifies the cocharacter matrices as Laurent polynomials over $\mathbb R$, hence after every base change. The entries belong to $B[T]$ exactly under the stated filtration equations. Every defining equation of $f(G)$ vanishes on the resulting invertible polynomial matrix after inverting $T$. Injectivity of $B[T]\to B[T,T^{-1}]$ gives factorization through $G$ and uniqueness. Evaluation at zero gives the equal-weight projection, which is multiplicative, natural, and the identity on the block-diagonal subgroup. Representability gives $r$ and $r^2=r$. The extension criterion identifies the filtration subgroups in any two faithful diagonal realizations. $\square$

**Corollary.** The kernel $U=\ker r$ is closed, and $U(X)$ is normal in $P_f(X)$ on every real test scheme $X$. A point $g\in P_f(B)$ lies in $U(B)$ precisely when $f(g)_{ij}=\delta_{ij}$ for $m_i\le m_j$. In particular $N=f(g)-1$ is nilpotent for every $g\in U(B)$.

**Proof.** The identity section is closed because $P_f$ is affine. The kernel is its inverse image, and normality follows on points. The equal-weight blocks of $f(g)$ must be identity blocks. Then $N$ strictly increases weights, so any power of degree at least the number of distinct weights is zero. $\square$

**Proposition (powers, logarithm, and exponential).** For $g\in U(B)$ there is a unique polynomial curve $p_g:\mathbb A^1_B\to U_B$ with $p_g(q)=g^q$ for every nonnegative integer $q$. It defines an additive one-parameter subgroup after every commutative $B$-algebra extension. For $N=f(g)-1$ with $N^d=0$, its matrix is
$$
M(T)=\sum_{j=0}^{d-1}\binom{T}{j}N^j=\exp(TL),
\qquad L=\log(1+N)=\sum_{j=1}^{d-1}\frac{(-1)^{j-1}}{j}N^j .
$$
Both series in nilpotent matrices are finite. With $\varepsilon^2=0$, the tangent point $p_g(\varepsilon)$ has matrix $1+\varepsilon L$ and reduces to the identity.

**Proof.** The binomial sum is invertible since its difference from the identity lies in the nilpotent ideal generated by $N$ in $B[N,T]$. It realizes $g^q$ at every nonnegative integer. A polynomial over a real algebra vanishing at these integers is zero, by invertibility of a real Vandermonde matrix in each bounded degree. Applying this to the equations of the closed subgroup $f(U)$ proves existence and uniqueness. Applying it successively in two variables to $M(S+T)=M(S)M(T)$ proves the addition law, which persists under every base change. The coefficient of $\varepsilon$ in $\binom{\varepsilon}{j}$ is $(-1)^{j-1}/j$ for $j>0$. Hence $M'(0)=L$. Differentiating the addition law at the identity gives $M'=ML$ with $M(0)=1$, whose coefficients are $L^j/j!$. This proves the finite exponential formula. $\square$

**Lemma (polynomial detection by dual numbers).** Let $B$ be a commutative real algebra. If $p\in
B[T]$ vanishes on every finite sum of square-zero elements in every commutative $B$-algebra, then
$p=0$. Consequently a morphism $\operatorname{Spec}B[T]\to Z$ into an affine real scheme factors
through a closed subscheme $Y$ whenever all these specializations factor through $Y$.

**Proof.** For each $n\ge1$ use $B[e_1,\dots,e_n]/(e_1^2,\dots,e_n^2)$. The coefficient of
$e_1\cdots e_n$ in $p(e_1+\cdots+e_n)$ is $n!$ times the coefficient of $T^n$ in $p$. The squarefree
monomials are a $B$-basis and $n!$ is invertible. Evaluation at zero gives the constant coefficient.
Apply the polynomial assertion to the pullbacks of the defining ideal of $Y$. $\square$

**Proposition (exponential coordinates).** Let $H\subseteq\mathrm{GL}_{n,\mathbb R}$ be closed and
let $L\in\operatorname{Mat}_n(B)$ be nilpotent. If $1+\varepsilon L\in
H(B[\varepsilon]/(\varepsilon^2))$, then $\exp(TL)\in H(B[T])$. In the specialization kernel $U$,
the logarithm and exponential give mutually inverse natural bijections between $U(B)$ and its
tangent points at the identity over $B$.

**Proof.** For every square-zero $t$ in a $B$-algebra, $1+tL$ belongs to $H$ by base change. The
finite exponential satisfies $\exp((s+t)L)=\exp(sL)\exp(tL)$, with inverse $\exp(-sL)$. Hence it
takes every finite sum of square-zero elements into $H$. Apply the lemma. For $U$ the tangent
equations make $L$ strictly weight-increasing, hence nilpotent. Conversely the polynomial power
curve of $g$ constructed above has tangent matrix $\log f(g)$. The finite identities $\log(\exp
L)=L$ and $\exp(\log f(g))=f(g)$ hold in the nilpotent matrix algebras involved, and all formulas
commute with base change. $\square$

**Corollary (smoothness).** If the ambient affine real group is of finite type, then $U$ is smooth.

**Proof.** Let $A=\mathcal O(U)$ and let $e:A\to\mathbb R$ be the counit. Tangent points over $B$
identify with $\mathbb R$-linear maps $\delta:A\to B$ such that
$\delta(ab)=e(a)\delta(b)+e(b)\delta(a)$. For a surjection of real algebras $D\to B$, an $\mathbb
R$-linear section lifts every such $\delta$ to a derivation into $D$, because $e$ has values in
$\mathbb R$. Exponential coordinates then lift every point of $U(B)$ to $U(D)$. Thus $U$ is formally
smooth. It is finitely presented because it is closed in an affine group of finite type over
$\mathbb R$. $\square$

**Proposition (contraction and grading).** Write $P$ for the weight-filtration subgroup and $r:P\to
P$ for specialization at zero. Polynomial conjugation defines an action of the multiplicative monoid
$\mathbb A^1$ on $P$ by group endomorphisms. Its restriction to $U=\ker r$ contracts $U$ to the
identity at zero. The coordinate Hopf algebra $A=\mathcal O(U)$ consequently has a grading
$A=\bigoplus_{j\ge0}A_j$ with $A_0=\mathbb R$. The coproduct preserves total degree. For each real
$s$, evaluation at $s$ gives a Hopf endomorphism in every coordinate realization of $U$.

**Proof.** Over a real algebra $B$ let $d_t$ be evaluation of polynomial conjugation at $t\in B$. On
each allowed matrix entry it multiplies by $t^{m_i-m_j}$. The polynomial conjugation formula gives
multiplicativity, $d_1=1$, $d_td_s=d_{ts}$ and compatibility with every change of coefficients. It
gives $d_0=r$, so $U$ is stable and $d_0(U)=1$. Evaluating the universal point over $A[T]$ gives an
algebra map $\delta:A\to A[T]$. If $\delta(a)=\sum_j a_jT^j$, the action law gives
$\delta(a_j)=a_jT^j$ by coefficient comparison in two variables. At $1$ this yields $a=\sum a_j$,
and at $0$ it gives $a_0=e(a)1$. The uniqueness of polynomial coefficients gives directness.
Multiplicativity gives $A_iA_j\subseteq A_{i+j}$. Since the action preserves group multiplication
and identity, coproduct and counit commute with the action. Comparing coefficients shows
$\Delta(A_j)\subseteq\bigoplus_{h+k=j}A_h\otimes A_k$. Evaluation gives the asserted Hopf maps.
$\square$

**Corollary (unipotence and geometric connectedness).** Every nonzero finite-dimensional right
comodule over a coordinate Hopf algebra of $U$ has a nonzero fixed vector. If the ambient group is
locally of finite type, $U$ is unipotent. It is geometrically connected.

**Proof.** For a comodule $\rho:V\to V\otimes A$, let $j$ be the largest degree occurring in the
coefficients of the coactions of a basis. Choose $v\in V$ and a linear functional $\lambda$
supported on $A_j$ with $w=(1\otimes\lambda)\rho(v)\ne0$. For a coefficient $a$ of degree at most
$j$, gradedness, $A_0=\mathbb R$, and the counit give $(1\otimes\lambda)\Delta(a)=\lambda(a)1$.
Applying $1\otimes1\otimes\lambda$ to coassociativity gives $\rho(w)=w\otimes1$. Unipotence follows
from the [[node:reductive_groups.unipotent_radical_definition|coordinate Hopf criterion]], since $U$
is a closed subgroup of the ambient affine group. After any field extension $F/\mathbb R$, a point
$x\in U_F$ and the identity lie in the image of the orbit map $\mathbb A^1_{\kappa(x)}\to U_F$, at
$1$ and $0$. The image is connected. Thus every point of $U_F$ lies in the identity component.
$\square$

**Proposition (the Levi retraction).** For $u\in\mathbb R^\times$ with $u>1$, put $L=Z_G(c(u))$. The
inclusion factors through $s:L\hookrightarrow P$, and $r=s\circ p$ for a retraction $p:P\to L$. A
homomorphism $x:K\to P$ satisfies $r\circ x=x$ precisely when it factors uniquely through $s$.
Multiplication gives an isomorphism of real schemes
$$
U\times_{\mathbb R}L\xrightarrow{\ \sim\ } P,\qquad (h,\ell)\longmapsto h\,s(\ell).
$$

**Proof.** Distinct integral weights give distinct real scalars $u^{m_i}$. Their pairwise
differences remain units after every real base change. By the
[[node:unitary_shimura.algebraic_imaginary_centralizer|diagonal centralizer criterion]], the points
of $L$ are exactly the block-diagonal points. The block-diagonal specialization therefore factors
through $L$ and fixes it pointwise. Naturality gives $p$ and $p\circ s=1$ as morphisms. The
factorization of a fixed $x$ is $p\circ x$ and is unique. Finally $\ker p=U$, and the inverse of
multiplication is the morphism $g\mapsto(g\,s(p(g))^{-1},p(g))$. The two compositions are identities
on every test scheme. $\square$

**Lemma (unipotent images).** Let $H,G$ be smooth affine real algebraic groups, with $H$
unipotent. A homomorphism $f:H\to G$ with zero differential on real Lie algebras is trivial as
a morphism of group schemes.

**Proof.** A tangent point of $H$ at $1$ over a real algebra $B$ is an $\mathbb R$-derivation
$\mathcal O(H)\to B$ relative to the counit. Composing it with any real linear functional on
$B$ gives a real tangent vector. Linear functionals separate points of $B$, so $df$ kills the
original tangent point as well. For $x\in H(B)$ its deviation from the identity in a closed
matrix realization is nilpotent by [[node:reductive_groups.unipotent_radical_definition|unipotence]]. The polynomial curve $u_x(T)$ in $H$
interpolating its powers satisfies $u_x(T+S)=u_x(T)u_x(S)$, by polynomial interpolation in
both variables. In a faithful realization of $G$, the curve $v=f\circ u_x$ therefore satisfies
$v'(T)=v(T)v'(0)=0$. Over a real algebra a polynomial of derivative zero is constant. Hence
$f(x)=v(1)=v(0)=1$. Taking the universal point proves the assertion. $\square$

**Proposition (the unipotent radical).** Let $G$ be smooth affine over $\mathbb R$ with
semisimple Lie algebra $\mathfrak g$, let $\mathfrak a$ be a split Cartan subalgebra, and let
$H_\nu$ be the Killing-form dual of the imaginary part of a real-linear $\nu:\mathfrak
a\to\mathbb C$. Let $L\subseteq G$ be closed with $L(\mathbb R)=Z_{G(\mathbb R)}(\exp(\mathbb
R H_\nu))$. Suppose $p:P\to L$ is an algebraic retraction with section $s$. For a smooth
affine normal unipotent subgroup $N\subseteq P$, the composite $q:N\to P\to L\to G$ has zero
differential. In the weight filtration attached to $\nu$, the kernel $U$ of block-diagonal
specialization is the unipotent radical of $P$.

**Proof.** The image $V$ of $dq$ lies in $\mathfrak l=Z_{\mathfrak g}(H_\nu)$. For
$X\in\mathfrak l$, the elements $g_t=\exp(tX)$ lie in $L(\mathbb R)$. Conjugation by $s(g_t)$
preserves $N$ by normality, and $q$ intertwines it with conjugation by $g_t$. Differentiation
gives $\operatorname{Ad}(g_t)V\subseteq V$ and then $[X,V]\subseteq V$. Every element of $V$
acts nilpotently on $\mathfrak g$ by the differential criterion for a unipotent source. The
[[node:unitary_shimura.imaginary_levi_cartan|vanishing criterion for such ideals of the Levi centralizer]] gives $V=0$. By the lemma, $q$ is trivial, so $p|_N=1$ since $L\hookrightarrow
G$ is a monomorphism. In the specialization splitting $U=\ker p$ is smooth, geometrically
connected, closed, normal and unipotent by the preceding results. It contains every smooth
geometrically connected normal unipotent subgroup by the assertion just proved. $\square$

**Lemma (weights of a diagonal Cartan element).** Let $\mathfrak a$ be a Cartan subalgebra of
a finite-dimensional real Lie algebra $\mathfrak g$. Write $\mathfrak g_\chi$ for the
generalized weight space of a functional $\chi$ on $\mathfrak a$. Thus $x\in\mathfrak g_\chi$
if, for every $h\in\mathfrak a$, some power of $\operatorname{ad}h-\chi(h)\operatorname{id}$
annihilates $x$. Let $\Phi$ consist of the nonzero weights with $\mathfrak g_\chi\ne0$.
Suppose a Lie homomorphism $D:\mathfrak g\to\mathfrak{gl}_n(\mathbb R)$ sends $H\in\mathfrak
a$ to $\operatorname{diag}(w_i)$. A nonzero entry $D(x)_{ij}$ for $x\in\mathfrak g_\chi$
satisfies $w_i-w_j=\chi(H)$. If $D$ is injective, $[H,x]=\chi(H)x$ on every $\mathfrak
g_\chi$.

**Proof.** Put $T=\operatorname{ad}H-\chi(H)\operatorname{id}$. The commutator formula gives
$D(T^kx)_{ij}=(w_i-w_j-\chi(H))^kD(x)_{ij}$. Choose $k$ for which $T^kx=0$. This gives the
assertion about entries and therefore $D([H,x])=\chi(H)D(x)$. $\square$

**Corollary.** Suppose also that $D$ is injective and every $\operatorname{ad}h$,
$h\in\mathfrak a$, is triangularizable over $\mathbb R$. Then
$$
\{x:D(x)_{ij}=0\text{ whenever }w_i\le w_j\}
=\bigoplus_{\chi(H)>0}\mathfrak g_\chi,\qquad
\ker(\operatorname{ad}H)=\bigoplus_{\chi(H)=0}\mathfrak g_\chi.
$$
The second sum includes the zero generalized weight space $\mathfrak g_0=\mathfrak a$. In
particular a regular $H$, meaning that every $\chi\in\Phi$ has $\chi(H)\ne0$, has Lie
centralizer $\mathfrak a$.

**Proof.** Decompose $\mathfrak g$ into its generalized weight spaces and collect summands
with the same value $\chi(H)$. Their images under $D$ are supported on entries with that
weight difference. Different differences have disjoint supports. Injectivity gives the first
formula. On each summand $\operatorname{ad}H$ acts by $\chi(H)$ by the lemma, giving the
second. $\square$

**Lemma (differential of a smooth equalizer).** For homomorphisms $f,g:K\to G$ of smooth
affine real algebraic groups whose equalizer $E$ is smooth, the image of
$\operatorname{Lie}(E(\mathbb R))$ in $\operatorname{Lie}(K(\mathbb R))$ is $\ker(df_1-dg_1)$.

**Proof.** A tangent point over the real dual numbers factors through the equalizer precisely
when its images under $f,g$ coincide. Its reduction in the equalizer is the identity because
the inclusion is a monomorphism. The comparison of real Lie tangent vectors with dual-number
points for smooth groups gives the formula. $\square$

**Theorem (the specialization at an arbitrary Cartan element).** Let $G$ be smooth affine over
$\mathbb R$, with $\mathfrak g=\operatorname{Lie}(G(\mathbb R))$ and a Cartan $\mathfrak a$
satisfying the triangularizability hypothesis above. Suppose that for a closed algebraic
embedding $f:G\hookrightarrow\mathrm{GL}_n$, an element $H\in\mathfrak a$ satisfies
$f(\exp(tH))=\operatorname{diag}(e^{tw_i})$ for every real $t$. Choose integers $m_i$ with
$m_i<m_j$ precisely when $w_i<w_j$. Let $P$ be the corresponding filtration subgroup and
$r:P\to P$ the homomorphism retaining the equal-weight entries on every algebra-valued point.
If $U=\ker r$ is smooth, the differential image of its inclusion in $G$ is
$\bigoplus_{\chi(H)>0}\mathfrak g_\chi$.

**Proof.** Put $D=df_1$. This is injective and $D(H)=\operatorname{diag}(w_i)$ by
differentiation. The tangent point $1+\varepsilon D(x)$ belongs to $U$ precisely when
$D(x)_{ij}=0$ for $m_i\le m_j$. The weight orders agree, so the preceding weight calculation
gives the image. $\square$

**Corollary (the split projection).** Suppose $P$ and $T$ are smooth and there are algebraic
maps $s:T\to P$, $p:P\to T$ with $ps=1_T$, $r=sp$. Then the differential image of $P$ in $G$
is the sum of the images of $U$ and $s(T)$. In particular, if the differential of $T\to G$ has
image $\mathfrak a$, the image of $P$ is $\mathfrak a+\bigoplus_{\chi(H)>0}\mathfrak g_\chi$.

**Proof.** Write $x=(x-ds_1dp_1x)+ds_1dp_1x$. The first summand lies in $\ker dr_1$, the
tangent space of $U$ by the equalizer lemma, and the second is in the image of $ds_1$.
$\square$

**Lemma (the exponential centralizer).** Let $j:A\to G$ be a homomorphism from a split real
torus to a smooth affine group, $H\in\operatorname{im}(dj_1)$, and $L=Z_G(\exp H)$. The
differential image of $L(\mathbb R)$ in $G(\mathbb R)$ is $\ker(\operatorname{ad}H)$.

**Proof.** The algebraic centralizer is smooth, and its real points centralize the entire
exponential line by the [[node:unitary_shimura.algebraic_imaginary_centralizer|split-torus comparison]]. Differentiating commutation gives one inclusion. If
$[H,X]=0$, then $\exp(tX)$ centralizes $\exp H$. Thus $\operatorname{Ad}(\exp H)X=X$, and the
smooth equalizer lemma applied to conjugation and the identity gives the reverse inclusion.
$\square$

**Corollary (the imaginary-parameter filtration).** For $\mathfrak g$ semisimple and
$\mathfrak a$ split, take $H=H_\nu$ in the ordered diagonal realization. Put
$b_\alpha=\operatorname{Im}\nu(\alpha^\vee)$. Write $\mathfrak u,\mathfrak l,\mathfrak p$ for
the differential images of the specialization kernel, its Levi $Z_G(\exp H_\nu)$ and the
filtration subgroup, respectively. Then
$$
\mathfrak u=\bigoplus_{b_\alpha>0}\mathfrak g_\alpha,\qquad
\mathfrak l=\mathfrak a\oplus\bigoplus_{b_\alpha=0}\mathfrak g_\alpha,\qquad
\mathfrak p=\mathfrak a\oplus\bigoplus_{b_\alpha\ge0}\mathfrak g_\alpha .
$$
The first formula only needs smoothness of $U$. For the full decomposition suppose the Levi
and filtration subgroup are smooth.

**Proof.** The sign of $\alpha(H_\nu)$ equals the sign of $b_\alpha$ by Killing-form duality
and positivity of the squared root length on a split Cartan. Apply the theorem to $U$, the
exponential centralizer lemma to the Levi, and the split projection to $P$. The sum is direct
by the root-space decomposition. $\square$

**Corollary (dominant imaginary part).** If $\operatorname{Im}\nu$ is dominant for a base
$\Pi$, the Levi roots are exactly those with coroot in the real span of the simple coroots
with $b_\beta=0$. The roots of $\mathfrak p$ are the positive roots and the Levi roots.

**Proof.** A positive coroot is a nonnegative integral combination of simple coroots. Its
evaluation under a dominant functional vanishes precisely when every simple coroot occurring
in it has value zero. Apply this to each root or its negative and use the displayed
decomposition. $\square$

**Proposition.** Let \(G\) be a smooth affine real algebraic group, and
let \(P\) and \(Q\) be smooth affine subgroups of \(G\).
Suppose \(P\) is geometrically connected and \(Q\) is closed. If the differential image of
\(P(\mathbb R)\) in \(\operatorname{Lie}(G(\mathbb R))\) is contained in
the corresponding image of \(Q(\mathbb R)\), then \(P\subseteq Q\) as
algebraic subgroups. If both subgroups are closed and geometrically connected,
equality of the differential images implies \(P=Q\).

**Proof.** The exponential of \(P(\mathbb R)\) maps a neighbourhood
of zero onto an open identity neighbourhood. By naturality of the
exponential and the inclusion of differential images, each point of
this neighbourhood has image in \(Q(\mathbb R)\). Let \(f\) be a global
regular function on \(G\) vanishing on \(Q\). Its pullback to \(P\)
vanishes on that identity neighbourhood. The coordinate algebra of a
smooth geometrically connected affine real algebraic group is integral.
A regular function on such a group that vanishes on a nonempty open
subset of its real points vanishes identically. The pullback of \(f\)
to \(P\) is therefore zero. The closed immersion \(Q\hookrightarrow G\)
gives a factorization of \(P\hookrightarrow G\) through \(Q\). The
factorization respects multiplication and the identity by cancellation
of the monomorphism \(Q\hookrightarrow G\). If both groups satisfy the
geometric connectedness hypothesis, the argument applies in both
directions.
\(\square\)

**Proposition.** Let \(G\) be a smooth affine real algebraic group, and
let \(s\in G(\mathbb R)\) have image \(\operatorname{diag}(w_1,\ldots,w_n)\)
under a closed immersion \(G\hookrightarrow\operatorname{GL}_n\), where
\(w_i\in\mathbb R^\times\) for every \(i\). The algebraic centralizer
\(Z_G(s)\) is smooth over \(\mathbb R\).

**Proof.** Put \(A=\mathcal O(G)\), and let \(\sigma\) be the
endomorphism of \(A\) induced by conjugation by \(s\). For each pair
\((i,j)\), let \(a_{ij}\in A\) be the corresponding matrix entry.
Then \(\sigma(a_{ij})=(w_i/w_j)a_{ij}\). Over any commutative real
algebra, a point lies in the centralizer if and only if its coordinate
homomorphism vanishes on every \(a_{ij}\) for which \(w_i\ne w_j\).

Let \(B\) be a commutative real algebra, let \(I\subseteq B\) satisfy
\(I^2=0\), and let \(x_0\in Z_G(s)(B/I)\). By smoothness of \(G\),
the coordinate homomorphism of \(x_0\) on \(A\) has a lift
\(\phi\colon A\to B\). The homomorphisms \(\phi\circ\sigma\) and
\(\phi\) agree modulo \(I\). Write \(d=\phi\circ\sigma-\phi\).
Since \(d(A)\subseteq I\), one has \(d(x)d(y)=0\) for all
\(x,y\in A\) and
\[
d(xy)=\phi(x)d(y)+d(x)\phi(y).
\]
Hence \(\phi+cd\) is an algebra homomorphism lifting the same point
for every \(c\in\mathbb R\). If \(w_i\ne w_j\), choose
\(c=(1-w_i/w_j)^{-1}\). The resulting lift vanishes on \(a_{ij}\)
and preserves vanishing on every matrix entry that was already zero,
since each matrix entry is an eigenvector of \(\sigma\).
After finitely many such corrections, the lift vanishes on all the
required entries and thus belongs to \(Z_G(s)(B)\). Its reduction
equals \(x_0\) because the centralizer is a closed subgroup of \(G\).
This proves formal smoothness. The centralizer is of finite presentation
over \(\mathbb R\) because it is closed in the affine group \(G\) of
finite type. It is therefore smooth.
\(\square\)

**Corollary.** In the specialization splitting for an imaginary
parameter from the original split Cartan, the algebraic centralizer
\(L=Z_G(\exp H_\nu)\) and the filtration group \(P\) are smooth.

**Proof.** The split torus admits a diagonal realization in a faithful
representation of \(G\). The exponential \(\exp H_\nu\) is in the
image of its real points, so the proposition applies. The specialization
kernel \(U\) is smooth by the preceding result on the radical.
Since \(P\simeq U\times_{\mathbb R} L\) as a scheme over \(\mathbb R\),
smoothness follows from stability under products.
\(\square\)

**Corollary.** For the specialization splitting, suppose the kernel
\(U\) and the Levi \(L\) are smooth and geometrically connected. Then
the filtration subgroup \(P\) is smooth and geometrically connected.

**Proof.** The first projection from \(U\times_{\mathbb R} L\) is the
base change of the structure morphism of \(L\), so it is smooth and
geometrically connected. Composing it with the structure morphism of
\(U\) preserves smoothness and geometric connectedness. For geometric
connectedness, both morphisms are universally open by smoothness.
Transport these properties through the specialization product
isomorphism.
\(\square\)

**Proposition.** Let \(P_+\) and \(P_-\) be the two closed
filtration subgroups for opposite weights \((m_i)\) and \((-m_i)\)
in a closed matrix realization of \(G\). Let \(U_-\) be the kernel
of specialization on \(P_-\). The multiplication morphism
\[
U_-\times_{\mathbb R}P_+\longrightarrow G
\]
is universally injective.

**Proof.** Let \(B\) be a commutative real algebra. For a point of
\(U_-(B)\), the \((i,j)\)-entry of its matrix agrees with the
identity matrix if \(m_j\leq m_i\). For a point of \(P_+(B)\),
that entry is zero if \(m_i<m_j\). The two conditions cover all
entries and force any point of the intersection to have identity
matrix. The closed immersion into the matrix group therefore gives
\(U_-(B)\cap P_+(B)=\{1\}\).

If \(u_1p_1=u_2p_2\), then \(u_2^{-1}u_1=p_2p_1^{-1}\) lies in
this intersection. Thus \(u_1=u_2\) and \(p_1=p_2\). In particular,
multiplication is injective on points over every field extension of
\(\mathbb R\). The field-valued point criterion for universal
injectivity gives the assertion.
\(\square\)

**Proposition.** Let \(k\) be an algebraically closed field, let
\(G\) be an irreducible algebraic group over \(k\), and let
\(U,P\subseteq G\) be algebraic subgroups. Suppose that multiplication
\(f\colon U\times_k P\to G\) is dominant and is injective on the
underlying scheme points. Then \(U\times_k P\) is irreducible.

**Proof.** Write \(D=U\times_k P\). The closures of the images
of the finitely many irreducible components of \(D\) cover \(G\),
since \(f\) is dominant. By irreducibility of \(G\), one of these
components, say \(C\), has dense image. If \(\xi\) is the generic
point of \(C\), then \(f(\xi)\) is the generic point of \(G\).

Fix a closed point \(x\) of \(C\), and let \(y\) be an arbitrary
closed point of \(D\). Both are \(k\)-rational. There exist
\(u_0\in U(k)\) and \(p_0\in P(k)\) such that
\(a(u,p)=(u_0u,pp_0)\) carries \(x\) to \(y\).
The automorphism \(b(g)=u_0gp_0\) of \(G\) satisfies
\(f\circ a=b\circ f\). Since \(b\) fixes the generic point of
\(G\), injectivity of \(f\) implies \(a(\xi)=\xi\).
Consequently \(a\) preserves \(C=\overline{\{\xi\}}\), and
\(y=a(x)\) belongs to \(C\). The closed points are dense in \(D\),
so \(C=D\).
\(\square\)

**Proposition (opposite multiplication for a split Cartan element).**
Let \(G\) be a smooth geometrically connected affine real algebraic
group. Let \(j:A\hookrightarrow G\) be a closed split torus whose
inclusion differential has image a Cartan subalgebra
\(\mathfrak a\subseteq\mathfrak g=\operatorname{Lie}(G(\mathbb R))\),
and suppose that \(\operatorname{ad}h\) is triangularizable over
\(\mathbb R\) for every \(h\in\mathfrak a\). Fix
\(H\in\mathfrak a\), and choose a faithful diagonal realization
and an ordered cocharacter of \(A\) as in the
[[node:unitary_shimura.algebraic_imaginary_centralizer|ordered cocharacter theorem]].
Let \(P_+\) and \(P_-\) be the filtration subgroups for the
integral weights and their negatives, respectively. Let \(U_+\)
and \(U_-\) be their specialization kernels, and put
\(L=Z_G(\exp H)\). Then multiplication
\[
\mu\colon U_-\times_{\mathbb R}P_+\longrightarrow G
\]
is dominant after every field extension of \(\mathbb R\).

**Proof.** The opposite weights are obtained by composing the
cocharacter with inversion on \(\mathbb G_m\); the real
exponential weights change sign under \(H\mapsto-H\). The
specialization kernels are smooth, and their differential images are
\[
\operatorname{im}(dU_-)=\sum_{\alpha(H)<0}\mathfrak g_\alpha,
\qquad
\operatorname{im}(dU_+)=\sum_{\alpha(H)>0}\mathfrak g_\alpha.
\]
The algebraic specialization is split by \(L\). Its differential
therefore gives
\[
\operatorname{im}(dP_+)=
\operatorname{im}(dU_+)+\operatorname{im}(dL)
=\sum_{\alpha(H)>0}\mathfrak g_\alpha+
\ker(\operatorname{ad}H).
\]
Here every differential is that of the original inclusion into
\(G\), and the last equality is the exponential centralizer
differential lemma. The diagonal Cartan action lemma puts every
generalized weight space of value zero on \(H\) in this kernel.
Every weight of negative value occurs in \(\operatorname{im}(dU_-)\),
and every weight of positive value occurs in
\(\operatorname{im}(dU_+)\). The generalized weight decomposition
thus gives
\[
\operatorname{im}(dU_-)+\operatorname{im}(dP_+)=\mathfrak g.
\]

The map on the product of the two real Lie algebras obtained by
exponentiating and multiplying has differential at zero equal to the
sum of the two inclusion differentials. It is surjective, so the
submersion theorem gives an open identity neighbourhood in the real
image of \(\mu\). Since \(G\) is smooth and geometrically connected,
a regular function vanishing on such a neighbourhood is zero.
Consequently the homomorphism of affine coordinate algebras induced by
\(\mu\) is injective. Tensoring with a field extension of \(\mathbb R\)
preserves this injection and hence preserves dominance.
\(\square\)

**Corollary (geometric connectedness).** The algebraic centralizer
\(L=Z_G(\exp H)\) is
geometrically connected under the hypotheses of the preceding
proposition.

**Proof.** Let \(k\) be any algebraically closed extension of
\(\mathbb R\). The group \(G_k\) is irreducible. The preceding
propositions show that \(\mu_k\) is dominant and injective on scheme
points. Hence \((U_-)_k\times_k(P_+)_k\) is irreducible. The
projection to \((P_+)_k\) is surjective, with section obtained from the
identity of \((U_-)_k\). The specialization projection
\((P_+)_k\to L_k\) is also surjective by its section. It follows that
\(L_k\) is irreducible and in particular connected.

For an arbitrary field extension \(B/\mathbb R\), the morphism
\(L_{\overline B}\to L_B\) is surjective. Connectedness therefore
descends from \(L_{\overline B}\) to \(L_B\), proving geometric
connectedness.
\(\square\)

**Corollary (the original regular torus).** Retain the hypotheses on
\(G\), \(A\), and \(\mathfrak a\) in the preceding proposition.
Let \(\Phi\) be the set of nonzero roots of \(\mathfrak a\).
If \(H\in\mathfrak a\) satisfies \(\alpha(H)\ne0\) for every
\(\alpha\in\Phi\), then
\[
Z_G(\exp H)=A
\]
as closed subgroup schemes of the original \(G\). No nondegeneracy
of the Killing form of \(\mathfrak g\) is assumed.

**Proof.** The ordered diagonal realization differentiates to an
injective matrix Lie homomorphism carrying \(H\) to a real diagonal
matrix. The regular Lie centralizer corollary gives
\(\ker(\operatorname{ad}H)=\mathfrak a\). The exponential
centralizer differential lemma therefore identifies the differential
image of \(Z_G(\exp H)\) with \(\mathfrak a\).

The algebraic centralizer is smooth by the split-torus exponential
smoothness theorem and geometrically connected by the preceding
corollary. Algebraic subgroup inclusion from differential inclusion
gives \(Z_G(\exp H)\subseteq A\). The original torus inclusion
factors through \(Z_G(\exp H)\) by the split-torus exponential
comparison. Thus \(A\subseteq Z_G(\exp H)\), proving equality.
\(\square\)

**Corollary.** Retain the split Cartan hypotheses of the preceding
corollary. The centralizer in the real-point group of the
exponentials of all elements of the split Cartan is the group of
real points of the original split torus.

**Proof.** A finite union of proper real root hyperplanes cannot
contain the Cartan. Choose a Cartan element outside their union.
The preceding corollary applied to that element bounds the centralizer
by the real points of the torus. Conversely, each Cartan element comes
from the tangent space of the split torus, and naturality of
exponentiation puts its exponential in that torus. The torus
is abelian, so its real points centralize every such exponential.
$\square$

**Corollary (filtration over the original torus).** Retain the
hypotheses on \(G\), \(A\), and \(\mathfrak a\) in the opposite
multiplication proposition, and suppose that
\(\alpha(H)\ne0\) for every nonzero root \(\alpha\).
There exist an ordered cocharacter of the original \(A\), a
faithful diagonal realization, and its closed filtration subgroup
\(P\subseteq G\), together with algebraic homomorphisms
\(s:A\to P\) and \(p:P\to A\), such that
\[
j_P\circ s=j_A,\qquad p\circ s=\operatorname{id}_A,
\]
and \(s\circ p\) is the original block-diagonal specialization.
Here \(j_A\) and \(j_P\) denote the original inclusions into
\(G\). The group \(P\) is smooth and geometrically connected.
For every commutative real algebra \(R\), the group \(P(R)\)
is solvable.

**Proof.** Choose the ordered diagonal cocharacter from the original
split torus. For every real unit \(u>1\), its centralizer is
\(Z_G(\exp H)=A\), by the regular centralizer corollary.
The algebraic specialization splitting therefore gives precisely
the asserted section and projection onto the original torus.
The specialization kernel is smooth. The isomorphism of schemes
\(U\times_{\mathbb R}A\simeq P\) proves smoothness of \(P\).
Dominance and universal injectivity of opposite multiplication imply
that \(P\) is geometrically irreducible, by the argument in the
geometric connectedness corollary. In particular, \(P\) is
geometrically connected.

On \(R\)-valued points, the kernel consists of matrices equal to
the identity outside entries with strictly positive weight difference.
Commutators successively raise the lower bound on those differences.
Since the finite set of weights is bounded, the derived series of
the kernel terminates. The quotient embeds in the abelian group
\(A(R)\), so \(P(R)\) is solvable. \(\square\)

**Corollary.** Suppose specialization of a cocharacter filtration
subgroup \(P\) factors as \(P\to A\to P\), where \(A\) is a
split torus. For every commutative real algebra \(D\), the group
\(P(D)\) is solvable.

**Proof.** Write \(U\) for the kernel of specialization. In the
faithful matrix representation defining the filtration, every
\(x\in U(D)\) is the identity plus a matrix supported on the pairs
with positive weight difference. For each integer \(r\geq1\), let
\(U_r(D)\) consist of the elements whose difference from the identity
has all its nonzero entries at weight differences at least \(r\).
Multiplication of matrices adds their lower bounds on weight
differences. The identity \(x^{-1}-1=-(x-1)x^{-1}\) and the
nonnegative weight bound for \(x^{-1}\) show that \(U_r(D)\) is
closed under inversion. The identity
\((xy-1)=(x-1)y+(y-1)\) gives closure under multiplication.

For \(x,y\in U_r(D)\), one has
\[
xyx^{-1}y^{-1}-1
=\bigl((x-1)(y-1)-(y-1)(x-1)\bigr)x^{-1}y^{-1}.
\]
Thus \([U_r(D),U_r(D)]\subseteq U_{r+1}(D)\), since
\(2r\geq r+1\). There are finitely many weights, so the derived
series of \(U(D)\) terminates. The kernel of \(P(D)\to A(D)\) lies
in \(U(D)\), and \(A(D)\) is abelian. Solvability of \(P(D)\)
follows. \(\square\)

**Definition.** Let \(G\) be a split real algebraic group with
split Cartan torus \(A\). For each root \(\alpha\), choose a nonzero
root vector \(X_\alpha\) and an algebraic curve
\(u_\alpha\colon\mathbb A^1_{\mathbb R}\to G\) with real values
\(u_\alpha(t)=\exp(tX_\alpha)\). For a set of roots \(R\), the
closed subgroup generated by \(A\) and the curves indexed by \(R\)
is the least closed subgroup scheme of \(G\) through which the
inclusion of \(A\) and all \(u_\alpha\) for \(\alpha\in R\) factor.

**Proposition.** Suppose \(K\subseteq G\) is a smooth geometrically
connected closed subgroup through which \(A\) factors. If the
differential of the inclusion of \(K\) has image
\[
\mathfrak a\oplus\bigoplus_{\alpha\in R}\mathfrak g_\alpha,
\]
then \(K\) is the closed subgroup generated by \(A\) and the curves
indexed by \(R\).

**Proof.** For \(\alpha\in R\), choose a tangent vector of \(K\)
mapping to \(X_\alpha\). Naturality of the exponential shows that
every real value of \(u_\alpha\) belongs to \(K(\mathbb R)\).
Each regular equation of \(K\) pulls back along \(u_\alpha\) to a
polynomial vanishing on \(\mathbb R\). Hence \(u_\alpha\) factors
through \(K\) as an algebraic morphism.

Let \(Q\subseteq G\) be any closed subgroup through which \(A\) and
the selected root curves factor. Lift the Cartan and the selected root
spaces to the Lie algebra of \(K(\mathbb R)\) by the inclusion
differential. This differential is injective, so the lifts span the
Lie algebra of \(K(\mathbb R)\). Each lift of a Cartan vector has
exponential line mapping into \(Q(\mathbb R)\), by naturality for the
torus inclusion. Each lift of a selected root vector has the same
property because its root space is one-dimensional and the prescribed
curve factors through \(Q\). Choose a finite spanning family of lifts.
The product of their exponential lines contains an open identity
neighbourhood in \(K(\mathbb R)\) by the submersion theorem. Each
regular equation of \(Q\) therefore vanishes on a nonempty open set of
\(K(\mathbb R)\) and hence on \(K\). The inclusion of \(K\) factors
through \(Q\), proving leastness.
\(\square\)

**Corollary.** Suppose the imaginary part of \(\nu\) is dominant.
Let \(I\) consist of the simple roots \(\beta\) for which
\(\operatorname{Im}\nu(\beta^\vee)=0\), and put
\[
R_I=\{\alpha:\alpha^\vee\in
\operatorname{span}_{\mathbb R}\{\beta^\vee:\beta\in I\}\}.
\]
The algebraic centralizer \(Z_G(\exp H_\nu)\) is generated by the
original split torus and the root groups indexed by \(R_I\). The
cocharacter filtration subgroup for the matched diagonal weights is
generated by the same torus and the root groups indexed by
\(\Phi^+\cup R_I\). These are the standard Levi and parabolic
descriptions by generators. Both identifications hold for every
choice of nonzero root vectors and their algebraic exponential curves.

**Proof.** The centralizer and the filtration subgroup are smooth and
geometrically connected. Their differential images are the Cartan
together with the root spaces of zero and nonnegative imaginary
coroot value, respectively. Dominance identifies the two root sets
with \(R_I\) and \(\Phi^+\cup R_I\). Apply the proposition to each
subgroup.
\(\square\)

**Corollary.** Let \(S\) be a set of distinct roots of a split
semisimple Lie algebra over \(\mathbb R\), and let
\(T\) be an endomorphism of \(V=\bigoplus_{\alpha\in S}\mathfrak g_\alpha\).
Suppose that for each \(\alpha\in S\), the restriction of \(T\) to
\(\mathfrak g_\alpha\) is multiplication by \(c_\alpha\in\mathbb R\).
Then
\[
\det(T)=\prod_{\alpha\in S}c_\alpha.
\]

**Proof.** The root spaces are independent, and each is one-dimensional.
Choose a nonzero vector in each root space. These vectors form a basis
of \(V\), and the matrix of \(T\) in that basis is diagonal with entries
\(c_\alpha\). The determinant formula follows.
\(\square\)

**Corollary.** Retain the hypotheses and notation of the preceding
proposition. For \(Y\in\mathfrak a\), the adjoint action of
\(\exp Y\) preserves the image of \(\operatorname{Lie}(U(\mathbb R))\).
Its determinant on that image is
\[
\det\!\left(\left.\operatorname{Ad}(\exp Y)\right|_{
  \bigoplus_{\alpha\in\Phi_\nu^+}\mathfrak g_\alpha}\right)
  = \exp\!\left(\sum_{\alpha\in\Phi_\nu^+}\alpha(Y)\right).
\]
In particular, its absolute determinant has the same value.

**Proof.** If \(X\in\mathfrak g_\alpha\), then
\([Y,X]=\alpha(Y)X\). Under the faithful matrix differential \(D\),
this gives
\[
D(Y)D(X)=D(X)\bigl(D(Y)+\alpha(Y)1\bigr).
\]
Exponentiating the intertwining identity and using commutation of
\(D(Y)\) with \(\alpha(Y)1\) gives
\[
e^{D(Y)}D(X)e^{-D(Y)}=e^{\alpha(Y)}D(X).
\]
The matrix realization takes \(\exp Y\) to \(e^{D(Y)}\) and
intertwines the adjoint actions. Since \(D\) is
injective, \(\operatorname{Ad}(\exp Y)\) acts on
\(\mathfrak g_\alpha\) by \(e^{\alpha(Y)}\). Applying the determinant
formula for the direct sum of root spaces gives the result.
\(\square\)

**Proposition (unipotent exponential).** If $U$ is a smooth unipotent real algebraic group,
the Lie exponential $\operatorname{Lie}(U(\mathbb R))\to U(\mathbb R)$ is a diffeomorphism. In
particular $U(\mathbb R)$ is simply connected.

**Proof.** Choose a closed matrix embedding with differential $D$. For $u\in U(\mathbb R)$ its
matrix is $1+N$ with $N$ nilpotent. The polynomial interpolation of its powers gives a tangent
vector with matrix $\log(1+N)$. For every Lie vector $X$ the matrix $D(X)$ is nilpotent by
unipotence, and the matrix exponential of $D(X)$ is the image of $\exp_U X$ by naturality. The
exponential and logarithm polynomials are inverse on nilpotent and unipotent matrices. Thus
the Lie exponential has inverse $u\mapsto D^{-1}(\log u)$, with $D^{-1}$ taken on its image.
Both maps are smooth since $D$ is injective and admits a linear left inverse. A real vector
space is simply connected. $\square$

**Lemma (Haar measure under automorphisms).** Let $a$ be a smooth automorphism of a
finite-dimensional real Lie group $U$ with smooth inverse. For every regular left Haar measure
$\mu$ and every measurable $E\subseteq U$,
$$
\mu(a(E))=|\det(da_1)|\,\mu(E).
$$
In particular this holds for the unipotent real points above.

**Proof.** Translate a positive density at $1$ to a left-invariant density $\omega$ on $U$.
Since $a$ is a homomorphism, $a^*\omega$ is left invariant and its value at $1$ is
$|\det(da_1)|\omega_1$. Integrate over $E$ and apply uniqueness of left Haar measure up to a
positive scalar. $\square$

**Corollary (Cartan conjugation).** Let $N$ be a smooth affine closed normal subgroup of a
real group scheme $K$, $f:K\to G$ a homomorphism to a smooth affine real group, $p\in
K(\mathbb R)$, and $q=f|_N$. Conjugation $c_p$ restricts to a smooth automorphism of
$N(\mathbb R)$ with
$$
dq_1\,d(c_p)_1=\operatorname{Ad}(f(p))\,dq_1.
$$
Suppose $N$ is unipotent, $q$ is a closed immersion, and $\operatorname{Lie}(G(\mathbb R))$ is
semisimple with split Cartan $\mathfrak a$. If $\operatorname{im}(dq_1)=\bigoplus_{\alpha\in
S}\mathfrak g_\alpha$ for a set $S$ of roots and $f(p)=\exp Y$ with $Y\in\mathfrak a$, the
Haar scaling factor of $c_p$ is $\exp(\sum_{\alpha\in S}\alpha(Y))$.

**Proof.** Normality restricts conjugation by $p$ and by $p^{-1}$ to inverse algebraic
morphisms of $N$. Differentiate $q(c_p(x))=f(p)q(x)f(p)^{-1}$. In the second assertion $dq_1$
is injective, and $\operatorname{Ad}(\exp Y)$ acts by $e^{\alpha(Y)}$ on the one-dimensional
root space $\mathfrak g_\alpha$. Take the product of these eigenvalues and apply the lemma.
$\square$

**Proposition (the modular character of a split extension).** Let $U,L,P$ be locally compact
Hausdorff groups with $U,L$ second countable. Suppose homomorphisms $i:U\to P$, $s:L\to P$
give a homeomorphism $(u,\ell)\mapsto i(u)s(\ell)$ and $i(U)$ is normal. Let $a_\ell$ be
conjugation by $s(\ell)$ on $U$, and define $\delta(\ell)$ by $\mu_U(a_\ell
E)=\delta(\ell)\mu_U(E)$. Write $\Delta_H(h)$ for the factor by which pushforward under right
translation by $h$ scales a left Haar measure on $H$. Then
$\Delta_P(s(\ell))=\delta(\ell)\Delta_L(\ell)$.

**Proof.** For $0\le f\in C_c(U)$ of positive integral,
$$
\delta(\ell)=\frac{\int_U f(a_\ell^{-1}u)\,d\mu_U(u)}
                   {\int_U f(u)\,d\mu_U(u)} .
$$
The action is continuous in multiplication coordinates. For $\ell$ in a compact neighbourhood
the supports in the numerator lie in one compact set, so $\delta$ is continuous. Composition
shows that it is multiplicative. In these coordinates
$\delta(\ell)^{-1}\,d\mu_U(u)\,d\mu_L(\ell)$ is a left Haar measure. Left translation by
$i(u_0)$ preserves the first measure, and translation by $s(\ell_0)$ has first-coordinate
pushforward factor $\delta(\ell_0)^{-1}$, cancelled by the change of density in the second
coordinate. Right translation by $s(\ell_0)$ fixes $u$ and right-translates $\ell$. Its
pushforward therefore scales the product density by $\delta(\ell_0)\Delta_L(\ell_0)$.
$\square$

**Corollary (normalization on the inducing Cartan).** For the specialization splitting
$U\rtimes L\simeq P$, multiplication induces a homeomorphism on real points with their
regular-function topologies. In the imaginary-parameter filtration assume the locally compact
and second countable hypotheses above and the prescribed positive-root differential image of
$U$. Put
$$
\rho_U=\tfrac12\sum_{\operatorname{Im}\nu(\alpha^\vee)>0}\alpha .
$$
For every $Y\in\mathfrak a$ there is a unique $\ell_Y\in L(\mathbb R)$ mapping to $\exp Y$.
Its conjugation on $U(\mathbb R)$ has Haar factor $e^{2\rho_U(Y)}$, its Levi modular character
is $1$, and
$$
\Delta_{P(\mathbb R)}(s(\ell_Y))=e^{2\rho_U(Y)},\qquad
\Delta_{P(\mathbb R)}(s(\ell_Y))^{1/2}=e^{\rho_U(Y)}.
$$

**Proof.** Multiplication and its inverse are morphisms of schemes and hence continuous on
real points in the stated topologies. Since $[Y,H_\nu]=0$, $\exp Y$ belongs to the real
centralizer, and the Levi inclusion is injective. Apply the Cartan conjugation formula to its
action on $U$. On the Levi Lie algebra the Cartan contributes determinant one and each Levi
root occurs with its negative. Thus $\operatorname{Ad}(\ell_Y)$ has determinant one. The Haar
lemma shows that conjugation by $\ell_Y$ preserves Levi Haar measure. Left invariance then
gives $\Delta_L(\ell_Y)=1$. Substitution in the split-extension formula gives both identities.
$\square$

**Corollary.** Let \(G\) be a smooth affine real algebraic group, let
\(A\hookrightarrow G\) be a closed split torus, and let \(H\) belong to
the image of its differential. There exist a faithful algebraic
representation of \(G\) and a cocharacter of \(A\) whose
weight-filtration stabilizer has \(Z_G(\exp H)\) as the equalizer of
specialization at zero and the identity. This equalizer admits the
retraction of the preceding propositions. Multiplication induces an
isomorphism of schemes \(U\times_{\mathbb R} Z_G(\exp H)\simeq P\), where
\(P\) is the filtration stabilizer and \(U\) is the kernel of its
specialization.

**Proof.** Choose the diagonal realization and integral cocharacter
given in [[node:unitary_shimura.algebraic_imaginary_centralizer]]. For
every \(u>1\), the centralizer of the image of \(c(u)\) in \(G\) equals
\(Z_G(\exp H)\) as a closed subgroup scheme. The splitting and
multiplication propositions apply to this representation and cocharacter.
\(\square\)

**Proposition.** Let \(G\) be a smooth affine real algebraic group and
let \(A\hookrightarrow G\) be a closed split torus whose differential
identifies \(\operatorname{Lie}(A(\mathbb R))\) with a split Cartan
subalgebra \(\mathfrak a\) of the semisimple real Lie algebra of \(G\).
Let \(\nu\colon\mathfrak a\to\mathbb C\) be real-linear, and let
\(H_\nu\in\mathfrak a\) be the dual of \(\operatorname{Im}\nu\) under the
restriction of the Killing form. There exist a cocharacter of \(A\)
and a faithful diagonal realization as in the preceding corollary
whose closed filtration stabilizer \(P\) contains \(A\) and
\(Z_G(\exp H_\nu)\). For every root \(\alpha\) of \(\mathfrak a\) and
every nonzero root vector \(X_\alpha\), let
\(u_\alpha\colon\mathbb A^1_{\mathbb R}\to G\) be the algebraic morphism
whose real values are \(\exp(tX_\alpha)\). Let \(U\) be the kernel of
specialization on \(P\). Then \(u_\alpha\) factors through \(P\) if and
only if
\[
\operatorname{Im}\nu(\alpha^\vee)\geq 0.
\]
The morphism \(u_\alpha\) factors through \(U\hookrightarrow P\hookrightarrow G\)
if and only if \(\operatorname{Im}\nu(\alpha^\vee)>0\).

**Proof.** Use the diagonal realization in
[[node:unitary_shimura.algebraic_imaginary_centralizer]]. Let \(w_i\) be
the real diagonal weights of the exponential line of \(H_\nu\), and
let \(m_i\) be the integral weights of the cocharacter. These weights
satisfy \(m_i<m_j\) if and only if \(w_i<w_j\). The preceding
corollary gives the inclusion of \(Z_G(\exp H_\nu)\) in \(P\), and
the original split torus factors through this centralizer.

Let \(D\) be the differential of the faithful matrix representation.
Differentiation along the exponential line gives
\(D(H_\nu)=\operatorname{diag}(w_i)\). The matrix of the bracket
\([H_\nu,X_\alpha]=\alpha(H_\nu)X_\alpha\) shows that a nonzero entry
of \(D(X_\alpha)\) at \((i,j)\) satisfies
\(w_i-w_j=\alpha(H_\nu)\). Since \(D(X_\alpha)\ne 0\), its entries with
\(m_i<m_j\) all vanish if and only if \(\alpha(H_\nu)\geq 0\).

If these entries vanish, the matrix exponential
\(\exp(tD(X_\alpha))\) preserves the weight filtration for every
real \(t\). The equations for \(P\), pulled back along \(u_\alpha\),
are polynomials that vanish for every real \(t\). Thus \(u_\alpha\)
factors through \(P\). Conversely, factorization implies that the
forbidden entries of \(\exp(tD(X_\alpha))\) vanish identically, and
differentiation at zero gives their vanishing in \(D(X_\alpha)\).
The sign comparison in
[[node:unitary_shimura.imaginary_parameter_centralizer]] identifies the
condition \(\alpha(H_\nu)\geq 0\) with the stated coroot inequality.

For \(U\) the entries with \(m_i\leq m_j\) must agree with the
identity matrix. If \(u_\alpha\) factors through \(U\), these entries
are constant along the matrix exponential, so differentiation at
zero gives their vanishing in \(D(X_\alpha)\). Since the differential
is nonzero, the matrix weight formula then gives
\(\alpha(H_\nu)>0\). Conversely, when \(\alpha(H_\nu)>0\),
\(D(X_\alpha)\) has entries only at strictly greater row weights.
Every positive power of \(D(X_\alpha)\) has the same vanishing
property, since a product of strictly weight-raising matrices is
strictly weight-raising. Such a matrix is nilpotent because there
are finitely many weights. Its exponential therefore differs from
the identity only at strictly greater row weights, so the real
values of \(u_\alpha\) belong to \(U(\mathbb R)\). Since \(U\) is closed
in \(G\), polynomial vanishing gives factorization of \(u_\alpha\)
through \(U\). The sign comparison and the vanishing criterion for
the coroot identify strict positivity on \(H_\nu\) with strict
positivity of \(\operatorname{Im}\nu(\alpha^\vee)\).
\(\square\)
