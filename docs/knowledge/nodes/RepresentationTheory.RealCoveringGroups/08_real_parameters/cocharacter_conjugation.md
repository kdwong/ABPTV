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
    - Langlands.RealCoveringGroups.tangentPoint_eq_one_of_zero_realDifferential
    - Langlands.RealCoveringGroups.unipotent_morphism_eq_zero_of_zero_realDifferential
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

**Auxiliary analytic results.** The reference edition also formalizes the supplementary analytic statements on this page. Their hypotheses and original proofs are recorded in the [reference exposition](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/cocharacter_conjugation.md) and the [list of supplementary declarations](../../../../../reduction/verification/proposition-8-1/supplementary-results.json). The metadata above lists the declarations retained in the compact edition.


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

**Lemma (smoothness of a diagonal centralizer).** Suppose $s\in G(\mathbb R)$ is diagonal with
nonzero entries $a_i$ in a closed matrix realization of the smooth affine real algebraic group
$G$. Then $Z_G(s)$ is smooth.

**Proof.** On the coordinate algebra, conjugation induces an automorphism $\sigma$ for which
the matrix coordinate $x_{ij}$ is an eigenvector of eigenvalue $a_i/a_j$. The centralizer is
cut out by those $x_{ij}$ with eigenvalue different from one. Over a square-zero extension
$B\to B/I$, lift a point of the centralizer to a homomorphism $\phi:\mathcal O(G)\to B$ using
smoothness of $G$. The difference $d=\phi\sigma-\phi$ takes values in $I$ and is a derivation
relative to $\phi$, since $I^2=0$. For each distinct eigenvalue $q\ne1$, replace $\phi$ by
$\phi+(1-q)^{-1}d$, computing $d$ for the current lift. This is an algebra homomorphism,
kills the coordinates of eigenvalue $q$, and preserves each previously attained zero. The
final lift belongs to the centralizer. Finite presentation and formal smoothness imply
smoothness. $\square$

**Corollary (the specialization splitting).** Let $j:A\hookrightarrow G$ be a closed split torus
and $H\in\operatorname{im}(dj_1)$. There are a faithful diagonal realization and a cocharacter
of $A$ whose specialization $r:P\to P$ has fixed subgroup $L=Z_G(\exp H)$. With $U=\ker r$,
multiplication gives $U\times_{\mathbb R}L\simeq P$. In particular $L$ and $P$ are smooth.
For any specialization splitting with smooth geometrically connected factors, $P$ is smooth
and geometrically connected.

**Proof.** The [[node:unitary_shimura.algebraic_imaginary_centralizer|ordered cocharacter theorem]]
gives $Z_G(c(u))=L$ for $u>1$. Apply the Levi retraction and the smoothness lemma in the same
realization. The kernel is smooth by its polynomial exponential coordinates. Smoothness and
geometric connectedness of the respective factors pass to their product. $\square$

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

**Lemma (closed subgroup inclusions and exponential curves).** Let $G$ be a smooth affine
real algebraic group and $Q\subseteq G$ a closed subgroup. Suppose $K$ is a smooth
geometrically connected affine subgroup of $G$. If a spanning family $X_1,\ldots,X_d$ of
$\operatorname{Lie}(K(\mathbb R))$ has exponential lines in $Q(\mathbb R)$ under inclusion,
then $K\subseteq Q$. In particular, for smooth $Q$, inclusion of the differential images
implies $K\subseteq Q$. Equality of differential images implies equality for smooth
geometrically connected closed subgroups.

If $Q$ is smooth and $u:\mathbb A^1_{\mathbb R}\to G$ satisfies $u(t)=\exp(tX)$ on real
points, then $u$ factors through $Q$ precisely when $X$ lies in its differential image.

**Proof.** Multiplication of the exponentials of $t_i X_i$ has surjective differential at
zero. Its image therefore contains an identity neighbourhood in $K(\mathbb R)$. Each regular
equation of $Q$ vanishes there, hence on $K$ by Zariski density of a real open neighbourhood
in a smooth geometrically connected real algebraic group. This proves the inclusion. Naturality
of the exponential gives the assertion for differential images in each direction. For $u$,
differentiate a factorization at zero for necessity. Conversely a lift of $X$ to the Lie
algebra of $Q$ puts all real values of $u$ in $Q(\mathbb R)$. The equations of $Q$ pull back to
polynomials vanishing on $\mathbb R$, so $u$ factors through $Q$. $\square$

**Corollary (root curves in the filtration).** Let $A\hookrightarrow G$ have split Cartan
differential image $\mathfrak a$ in a semisimple real Lie algebra. For the arbitrary parameter
$\nu$ and ordered cocharacter of the imaginary-parameter filtration, $P$ contains both $A$
and $L=Z_G(\exp H_\nu)$. For each root $\alpha$, choose $0\ne X_\alpha\in\mathfrak g_\alpha$
and the algebraic curve $u_\alpha$ with real values $\exp(tX_\alpha)$. Then
$$
\begin{aligned}
u_\alpha\text{ factors through }U &\iff b_\alpha>0,\\
u_\alpha\text{ factors through }L &\iff b_\alpha=0,\\
u_\alpha\text{ factors through }P &\iff b_\alpha\ge0 .
\end{aligned}
$$

**Proof.** The torus is abelian and $\exp H_\nu$ belongs to its real points, so
$A\subseteq L\subseteq P$. Apply the lemma to the three smooth subgroups and their
differential images in the imaginary-parameter filtration. The sign is that of
$\alpha(H_\nu)$ by the [[node:unitary_shimura.imaginary_parameter_centralizer|coroot criterion]].
$\square$

**Lemma (opposite multiplication).** In any closed matrix realization with integral weights
$(m_i)$, let $P_+,P_-$ be the two opposite filtration subgroups and $U_+,U_-$ their
specialization kernels. Multiplication $\mu:U_-\times_{\mathbb R}P_+\to G$ is universally
injective. More generally, over an algebraically closed field $k$, if a multiplication
$V\times_k Q\to G'$ of algebraic subgroups is dominant and injective on scheme points and
$G'$ is irreducible, then $V\times_k Q$ is irreducible.

**Proof.** Over every commutative real algebra the conditions defining $U_-$ and $P_+$
force their intersection to be the identity. Indeed, entries with $m_i\ge m_j$ of a point
in $U_-$ are those of the identity, and $P_+$ forces the other entries to vanish. Comparing
$u_1p_1=u_2p_2$ proves injectivity on all algebra-valued points.

For the second assertion, dominance and the finite number of components give a component
whose generic point maps to the generic point of $G'$. This preimage is unique by
injectivity. Left translation in $V(k)$ and right translation in $Q(k)$ act on the product
and induce translations on $G'$ fixing its generic point. Hence these translations preserve
the component. They act transitively on the closed points of $V\times_k Q$, so the component
contains every closed point and equals the product. $\square$

**Proposition (the centralizer of a split Cartan element).** Let $G$ be a smooth geometrically
connected affine real algebraic group. Suppose a closed split torus $A$ has differential
image a Cartan subalgebra $\mathfrak a$ of $\mathfrak g=\operatorname{Lie}(G(\mathbb R))$,
and $\operatorname{ad}h$ is triangularizable on $\mathfrak g$ for each $h\in\mathfrak a$.
For $H\in\mathfrak a$, take the ordered
realization and the two opposite filtrations above. Then $\mu$ is dominant after every
field extension of $\mathbb R$, and $L=Z_G(\exp H)$ is geometrically connected. If every
nonzero weight $\alpha$ satisfies $\alpha(H)\ne0$, then $L=A$ as subgroup schemes of $G$.
The centralizer of $\exp(\mathfrak a)$ in $G(\mathbb R)$ is $A(\mathbb R)$.

**Proof.** Group the generalized weight spaces according to the sign of their value on $H$.
The differential formulas for $U$, $L$ and the split projection identify the negative sum
with the image of $dU_-$ and the zero and positive sums with the image of $dP_+$. Thus
$d\mu$ at the identity is surjective. The real submersion theorem places a nonempty open
set in its image. By real Zariski density $\mu^*$ is injective on affine coordinate
algebras. Tensoring with any extension field preserves injectivity and hence dominance.

Over any algebraically closed extension the smooth connected group $G$ is irreducible.
The preceding lemma makes the source of $\mu$ irreducible. Projection onto $P_+$ and
specialization from $P_+$ onto $L$ both admit sections, so $L$ is geometrically irreducible.
For regular $H$, the zero weight sum is $\mathfrak a$ and the smooth groups $L,A$ are
geometrically connected. Equality follows from their equal differential images. Choose such
an $H$ outside the finite union of root hyperplanes. The centralizer of $\exp(\mathfrak a)$
is then contained in $A(\mathbb R)$, and the opposite inclusion follows from commutativity
of $A$ and naturality of the exponential. $\square$

**Corollary (solvability of the filtration subgroup).** Whenever specialization factors
through a split torus, $P(B)$ is solvable for every commutative real algebra $B$.
In the regular case of the preceding proposition, the section $s:A\to P$ satisfies
$j_Ps=j_A$ for the original inclusions into $G$. The retraction $p:P\to A$ satisfies
$ps=1$ and $sp=r$, and $P$ is smooth and geometrically connected.

**Proof.** In the algebra of matrices preserving the weight filtration let $J_t$ consist
of matrices supported on entries with $m_i-m_j\ge t$. Then $J_tJ_h\subseteq J_{t+h}$
and $J_t=0$ for all large $t$. Thus $1+J_1$ is a nilpotent group since
$[1+J_t,1+J_h]\subseteq1+J_{t+h}$ for $t,h\ge1$, by reduction modulo $J_{t+h}$.
The kernel of $P(B)\to A(B)$ lies in $1+J_1$, and the image is abelian. In the regular
case the Levi retraction has target $L=A$. Its product description and the smoothness
and geometric connectedness of $U$ and $A$ give the last assertion. $\square$

**Proposition (generation by root groups).** Let $G$ be split with split Cartan torus $A$,
and let $R$ be a set of roots. For each $\alpha\in R$ choose a nonzero root vector and its
algebraic exponential curve $u_\alpha$. A smooth geometrically connected closed
$K\subseteq G$ containing $A$ and with differential image
$\mathfrak a\oplus\bigoplus_{\alpha\in R}\mathfrak g_\alpha$ is the least closed subgroup
through which $A$ and all the $u_\alpha$ factor.

**Proof.** Each $u_\alpha$ factors through $K$ by the exponential-curve criterion. In any
closed subgroup through which the selected curves and $A$ factor, the exponential lines of
the Cartan and the chosen root vectors have their real values. Their lifts span
$\operatorname{Lie}(K(\mathbb R))$, since each root space is one-dimensional. The closed
subgroup inclusion lemma gives the assertion. $\square$

**Corollary (the standard Levi and parabolic).** For dominant $\operatorname{Im}\nu$, put
$I=\{\beta\in\Pi:b_\beta=0\}$ and
$R_I=\{\alpha:\alpha^\vee\in\operatorname{span}_{\mathbb R}\{\beta^\vee:\beta\in I\}\}$.
The centralizer $L$ and the filtration subgroup $P$ are generated as closed subgroups by
$A$ and the root groups for $R_I$ and $\Phi^+\cup R_I$, respectively.

**Proof.** Both groups are smooth and geometrically connected by the centralizer proposition
and the specialization splitting. The dominant imaginary-part corollary identifies their
differential images with the stated sums. Apply the generation proposition. $\square$

**Lemma (determinants on root spaces).** For a set $S$ of distinct roots of a split
semisimple real Lie algebra, an endomorphism acting by $c_\alpha$ on
$\mathfrak g_\alpha$ has determinant $\prod_{\alpha\in S}c_\alpha$ on
$\bigoplus_{\alpha\in S}\mathfrak g_\alpha$. In particular, for $Y\in\mathfrak a$ the
adjoint action of $\exp Y$ preserves the Lie image of $U$ with determinant
$\exp(\sum_{b_\alpha>0}\alpha(Y))$, which is positive.

**Proof.** Nonzero vectors in the distinct one-dimensional root spaces form a basis of
their sum. On each summand, $\operatorname{Ad}(\exp Y)=\exp(\operatorname{ad}Y)$ acts
by $e^{\alpha(Y)}$. Take the product and apply the differential image formula for $U$.
$\square$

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
is injective, so the root-space determinant lemma gives the determinant of $d(c_p)_1$.
Apply the Haar measure lemma.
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
