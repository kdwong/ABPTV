---
id: unitary_shimura.orthogonal_rank_one_rotations
title: Rank-one actions and rotation weights in split orthogonal coordinates
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.sl2_iwasawa_coordinates
- unitary_shimura.rank_one_rotation_lift
- unitary_shimura.periodic_compact_spectrum
- unitary_shimura.tensor_product_irreducibility
- unitary_shimura.orthogonal_product_split_diagonal
- unitary_shimura.semisimple_root_normalization
- unitary_shimura.root_rotation_fixed_subgroup
- unitary_shimura.type_a_compact_plane_rotation
- unitary_shimura.type_a_compact_lie_algebra
- unitary_shimura.sl2_tangent_matrix
- unitary_shimura.lie_group_exponential
- unitary_shimura.linear_rank_one_integration
- unitary_shimura.compact_type_level
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalLongRootSL2
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalLongSumRootSL2
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalShortRootSL2
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalTensorSimultaneousRotation
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalTensorPairedWeightBounds
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductRotationLevel
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductFactorWeights
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialLinearBlockExtension
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalRootBlockCoordinates
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalSplitCartanBlockExtension
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalLongRootPlaneInclusion
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalShortRootPlaneInclusion
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalRootUnipotentDifferential
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootRotationComparison
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixInverseTransposeDifferential
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixGroupLieDifferential
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalPrescribedRootRotations
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalRootProjectionExp
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalProjectedRootRotations
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootHomQuarterReflection
  declarations:
  - Langlands.RealCoveringGroups.orthogonalLongRootSL2
  - Langlands.RealCoveringGroups.orthogonalLongRootSL2_preserves_form
  - Langlands.RealCoveringGroups.continuous_orthogonalLongRootSL2_matrix
  - Langlands.RealCoveringGroups.orthogonalLongRootSL2_transpose
  - Langlands.RealCoveringGroups.orthogonalLongRootSL2_rotation
  - Langlands.RealCoveringGroups.orthogonalLongRootSL2_diagonal
  - Langlands.RealCoveringGroups.orthogonalLongSplitCartan
  - Langlands.RealCoveringGroups.orthogonalLongRootSL2_cartan_mul_unipotent
  - Langlands.RealCoveringGroups.sl2Diagonal_mul_unipotent
  - Langlands.RealCoveringGroups.orthogonalLongSumRootSL2
  - Langlands.RealCoveringGroups.orthogonalLongSumRootSL2_preserves_form
  - Langlands.RealCoveringGroups.continuous_orthogonalLongSumRootSL2_matrix
  - Langlands.RealCoveringGroups.orthogonalLongSumRootSL2_transpose
  - Langlands.RealCoveringGroups.orthogonalLongSumRootSL2_rotation
  - Langlands.RealCoveringGroups.orthogonalLongSumRootSL2_diagonal
  - Langlands.RealCoveringGroups.orthogonalLongSumRootSL2_cartan_mul_unipotent
  - Langlands.RealCoveringGroups.orthogonalShortRootSL2
  - Langlands.RealCoveringGroups.orthogonalShortRootSL2_preserves_form
  - Langlands.RealCoveringGroups.continuous_orthogonalShortRootSL2_matrix
  - Langlands.RealCoveringGroups.orthogonalShortRootSL2_transpose
  - Langlands.RealCoveringGroups.orthogonalShortRootSL2_rotation
  - Langlands.RealCoveringGroups.orthogonalShortRootSL2_diagonal
  - Langlands.RealCoveringGroups.externalTensor_hasEigenvalue_scaled_rotations
  - Langlands.RealCoveringGroups.externalTensor_absIntegerWeights_le_two_of_long_rotations
  - Langlands.RealCoveringGroups.externalTensor_leftWeights_le_one_of_doubled_rotation
  - Langlands.RealCoveringGroups.externalTensor_pairedPeriodicWeightBounds
  - Langlands.RealCoveringGroups.orthogonalPairedPlaneRotation
  - Langlands.RealCoveringGroups.orthogonalPairedPlaneRotation_zero
  - Langlands.RealCoveringGroups.contMDiff_orthogonalPairedPlaneRotation
  - Langlands.RealCoveringGroups.orthogonalDoubledPlaneRotation
  - Langlands.RealCoveringGroups.orthogonalDoubledPlaneRotation_zero
  - Langlands.RealCoveringGroups.contMDiff_orthogonalDoubledPlaneRotation
  - Langlands.RealCoveringGroups.orthogonalPairedPlaneRotation_normBound_all
  - Langlands.RealCoveringGroups.orthogonalDoubledPlaneRotation_normBound_all
  - Langlands.RealCoveringGroups.externalTensor_orthogonalPairedPlaneWeightBounds
  - Langlands.RealCoveringGroups.externalTensor_orthogonalDoubledPlaneWeightBound
  - Langlands.RealCoveringGroups.exists_orthogonalProductFactors_of_referenceLongRotationBounds
  - Langlands.RealCoveringGroups.specialLinearExtendByIdentity
  - Langlands.RealCoveringGroups.specialLinearExtendByIdentity_matrix
  - Langlands.RealCoveringGroups.specialLinearExtendByIdentity_transpose
  - Langlands.RealCoveringGroups.specialLinearExtendByIdentity_mul_eq
  - Langlands.RealCoveringGroups.specialLinearExtendByIdentity_preserves_form
  - Langlands.RealCoveringGroups.orthogonalRootBlockCoordinates
  - Langlands.RealCoveringGroups.orthogonalRootBlockCoordinates_form
  - Langlands.RealCoveringGroups.orthogonalRootBlockCoordinates_blockDiagonal
  - Langlands.RealCoveringGroups.orthogonalRootBlockCoordinates_extend_splitCartan
  - Langlands.RealCoveringGroups.orthogonalRootBlockCoordinates_splitCartan
  - Langlands.RealCoveringGroups.orthogonalLongRootPlaneInclusion
  - Langlands.RealCoveringGroups.orthogonalLongRootPlaneInclusion_preserves_form
  - Langlands.RealCoveringGroups.continuous_orthogonalLongRootPlaneInclusion_matrix
  - Langlands.RealCoveringGroups.orthogonalLongRootPlaneInclusion_transpose
  - Langlands.RealCoveringGroups.orthogonalLongRootPlaneInclusion_rotation
  - Langlands.RealCoveringGroups.orthogonalLongRootPlaneInclusion_diagonal
  - Langlands.RealCoveringGroups.orthogonalLongRootPlaneInclusion_cartan_mul_unipotent
  - Langlands.RealCoveringGroups.orthogonalShortRootPlaneInclusion
  - Langlands.RealCoveringGroups.orthogonalShortRootPlaneInclusion_preserves_form
  - Langlands.RealCoveringGroups.continuous_orthogonalShortRootPlaneInclusion_matrix
  - Langlands.RealCoveringGroups.orthogonalShortRootPlaneInclusion_transpose
  - Langlands.RealCoveringGroups.orthogonalShortRootPlaneInclusion_rotation
  - Langlands.RealCoveringGroups.orthogonalShortRootPlaneInclusion_diagonal
  - Langlands.RealCoveringGroups.orthogonalShortRootPlaneInclusion_cartan_mul_unipotent
  - Langlands.RealCoveringGroups.orthogonalSplitCartanCurve
  - Langlands.RealCoveringGroups.hasDerivAt_orthogonalSplitCartanCurve_zero
  - Langlands.RealCoveringGroups.orthogonalLongRootPlaneInclusion_tangent_weight
  - Langlands.RealCoveringGroups.orthogonalShortRootPlaneInclusion_tangent_weight
  - Langlands.RealCoveringGroups.IsNormalizedRootRotation.project_eq_map_sl2Rotation_or_neg_of_same_root
  - Langlands.RealCoveringGroups.mfderiv_comp_inv_linear
  - Langlands.RealCoveringGroups.contMDiff_sl2InverseTranspose
  - Langlands.RealCoveringGroups.sl2TangentLieEquiv_inverseTranspose
  - Langlands.RealCoveringGroups.matrixGroupLieDifferential
  - Langlands.RealCoveringGroups.matrixGroupLieDifferential_apply
  - Langlands.RealCoveringGroups.matrixGroupLieDifferential_mem_skewAdjoint
  - Langlands.RealCoveringGroups.matrixGroupHom_preserves_form_and_det_of_skewAdjoint
  - Langlands.RealCoveringGroups.matrixGroupHom_inverseTranspose_of_differential
  - Langlands.RealCoveringGroups.IsNormalizedRootRotation.matrix_eq_sl2Rotation_or_neg
  - Langlands.RealCoveringGroups.IsNormalizedRootRotation.matrix_eq_orthogonalLongPlaneRotations
  - Langlands.RealCoveringGroups.IsNormalizedRootRotation.matrix_eq_orthogonalShortPlaneRotation
  - Langlands.RealCoveringGroups.IsNormalizedRootHom.matrixExp_eq_sl2Rotation_or_neg
  - Langlands.RealCoveringGroups.IsNormalizedRootHom.matrixExp_eq_orthogonalLongPlaneRotations
  - Langlands.RealCoveringGroups.IsNormalizedRootHom.matrixExp_eq_orthogonalShortPlaneRotation
  - Langlands.RealCoveringGroups.IsNormalizedRootRotation.matrix_eq_exp_of_injective_projection
  - Langlands.RealCoveringGroups.IsNormalizedRootRotation.compactCurve_eq_or_reverse_of_blockExponentials
  - Langlands.RealCoveringGroups.IsNormalizedRootRotation.typeB_compactCurve_eq_standard
  - Langlands.RealCoveringGroups.exists_typeB_referenceCompactCurves
  - Langlands.RealCoveringGroups.cartan_root_hom_exp_quarter_intertwines
verification:
  alignment: pending
---

# Rank-one actions and rotation weights in split orthogonal coordinates

For $t\in\mathbb R$, let $R(t)$ be the rank-one rotation with
first row $(\cos t,\sin t)$ and second row $(-\sin t,\cos t)$,
and let $D(t)=\operatorname{diag}(e^t,e^{-t})$ in
$\operatorname{SL}_2(\mathbb R)$. For $s\in\mathbb R$, write
$$
H(s)=\begin{pmatrix}\cosh s&\sinh s\\ \sinh s&\cosh s\end{pmatrix}.
$$

**Proposition.** On two positive and two negative coordinates,
there are determinant-one rank-one actions preserving the form
$\operatorname{diag}(1,1,-1,-1)$ and commuting with transposition.
For the long difference-root action, $R(t)$ acts on the positive
and negative planes by $R(t),R(t)$ and $D(t)$ acts on the two
paired planes by $H(t),H(-t)$. For the long sum-root action, the
corresponding rotations are $R(t),R(-t)$ and the paired actions
are $H(t),H(t)$.

**Proof.** In isotropic coordinates the difference-root action is
$g\mapsto\operatorname{diag}(g,g^{-\mathsf T})$. This action
preserves the form pairing the two summands, has determinant one,
and commutes with transposition. Conjugating by the change of
basis with block rows $(I,I)$ and $(I,-I)$ takes that form, up
to a scalar, to the stated signature form. The change of basis
is a scalar multiple of an orthogonal matrix, so the conjugated
action commutes with transposition. For rotations, $g^{-\mathsf T}=g$.
For $D(t)$ the change of basis gives the hyperbolic blocks of
parameters $t,-t$. To get the sum-root action, conjugate by the
reflection negating the second negative coordinate. This changes
the sign of the off-diagonal hyperbolic entries on the second
paired plane and reverses the negative-plane rotation. $\square$

**Proposition.** The rank-one action by conjugation on the trace-zero
matrices, in the coordinates
$$
(x,y,z)\longmapsto
\begin{pmatrix}x&y+z\\ y-z&-x\end{pmatrix},
$$
has determinant one, preserves $x^2+y^2-z^2$, and commutes with
transposition of the acting element. The element $R(t)$ acts by
$R(2t)$ on $(x,y)$ and fixes $z$. The element $D(t)$ acts by
$H(2t)$ on $(y,z)$ and fixes $x$.

**Proof.** For a general matrix $A$ with entries $a,b,c,d$ in
row order, the operator $X\mapsto AX\operatorname{adj}(A)$ takes
trace-zero matrices to trace-zero matrices. In the displayed
coordinates, expansion gives determinant $(ad-bc)^3$ for this
operator, and the pullback of the quadratic form is
$(ad-bc)^2(x^2+y^2-z^2)$. Transposing $A$ transposes its coordinate
operator. When $ad-bc=1$, the operator is conjugation by $A$.
Substitution of the rotation entries gives the double-angle
identities, while substitution of the diagonal entries gives
the hyperbolic formula. $\square$

**Proposition.** Let the positive and negative coordinate sets of
a real orthogonal space be finite. Choose active coordinates of
signature $(2,2)$ for either long-root action, or of signature $(2,1)$
for the short-root action. Extension by the identity on the remaining
coordinates gives a determinant-one homomorphism preserving the
full signature form and commuting with transposition. Its compact
rotations are the indicated coordinate-plane rotations in the full
positive and negative factors.

Suppose the chosen active paired coordinates agree with the ambient
pairing. The image of $D(t)$ is then the ambient paired Cartan matrix
with hyperbolic parameters $t,-t$ for the long difference root,
$t,t$ for the long sum root, and $2t$ on the single paired plane for
the short root. All complementary parameters are zero.

**Proof.** In active and complementary coordinates the extension
is the block diagonal matrix with the active action and the identity.
Multiplicativity, determinant one, and compatibility with transposition
follow from block operations and simultaneous reindexing. The
signature form restricts to the active and complementary forms
as a direct sum. The preservation assertion follows from the
active preservation formula. Regrouping the positive and negative
coordinates gives the asserted full compact rotations. On the
split diagonal, the active Cartan blocks are those in the preceding
propositions. They occupy the same paired coordinate positions in
the full space. The identity on the remaining coordinates gives
the hyperbolic block of parameter zero on every complementary pair.
$\square$

**Proposition.** Let $x=(x_j)$ be the hyperbolic parameters of a
split Cartan element, and suppose the pairing preserves the
decomposition into active and complementary coordinates. Conjugation
by this element takes the image of the upper unipotent
$\begin{psmallmatrix}1&u\\0&1\end{psmallmatrix}$ to the image with
parameter $e^{\alpha(x)}u$, where $\alpha(x)$ is $x_i-x_j$ for the
long difference root, $x_i+x_j$ for the long sum root, and $x_i$
for the short root on the pair indexed by $i$. In particular, if
$E$ is the tangent of the corresponding upper unipotent image at
zero and $H$ is the tangent of the Cartan curve with parameters
$t x$ at zero, then $HE-EH=\alpha(x)E$.

**Proof.** In the isotropic coordinates for the long difference
root, the relevant diagonal entries on the defining summand are
$e^{x_i},e^{x_j}$. Their ratio multiplies the upper entry by
$e^{x_i-x_j}$. Taking inverse transposes gives the equation on the
dual summand. Conjugation by the reflection of the second negative
coordinate replaces $x_j$ by $-x_j$ and gives the sum-root equation.
The short-root Cartan matrix is the image of $D(x_i/2)$, whose ratio
of diagonal entries is $e^{x_i}$. The full Cartan matrix is the direct
sum of its active and complementary Cartan matrices, while the
rank-one image is the identity on the complement.

Write $A(t)$ for the Cartan curve of parameters $t x$ and $U(u)$
for the upper unipotent image. Differentiation in $u$ of
$A(t)U(u)=U(e^{t\alpha(x)}u)A(t)$ at zero gives
$A(t)E=e^{t\alpha(x)}EA(t)$. Differentiation at $t=0$ yields the
assertion. The tangent $H$ has zero diagonal blocks and rectangular
off-diagonal blocks with entry $x_j$ at the paired positions.
$\square$

**Proposition.** Let $G$ be a real Lie group in the semisimple
splitting setting with Cartan involution negating the split Cartan
subalgebra. Suppose a smooth rank-one homomorphism
$f\colon\operatorname{SL}_2(\mathbb R)\to G$ has nonzero
Cartan-compatible differential whose upper-root vector belongs to
the root space of the prescribed normalized root rotation. Then
the projected prescribed curve agrees with $f(R(t))$ for all $t$,
or with $f(R(-t))$ for all $t$.

**Proof.** The Cartan-compatible rank-one Lie homomorphisms for
the same root have compact generators equal up to sign. The
one-parameter subgroup identity identifies the projected prescribed
curve with the exponential of its generator. The differential
formula for $f$ identifies $f(R(t))$ with the exponential of its
own generator with parameter $t$. Substituting either sign gives
the corresponding identity for the whole curve. $\square$

**Proposition.** Let $V,W$ be smooth finite-dimensional complex
representations of two real Lie groups. Let $\gamma,\eta$ be
smooth one-parameter subgroups in the two groups. The imaginary
orbit differential is $i$ times the derivative at zero of the
representation along the specified curve. Suppose the two
imaginary orbit differentials have eigenvalues $a,b$, respectively.
For $c,d\in\mathbb R$, the imaginary orbit differential of the
external tensor product along $t\mapsto(\gamma(ct),\eta(dt))$
has eigenvalue $ca+db$.

**Proof.** Choose nonzero factor eigenvectors $v,w$. There exist
linear functionals taking value one at $v,w$, so $v\otimes w\ne0$.
The one-parameter orbit identities give
$$
(\gamma(ct),\eta(dt))(v\otimes w)
   =e^{-i(ca+db)t}(v\otimes w).
$$
Differentiating at zero and multiplying by $i$ gives the stated
eigenvalue. $\square$

**Corollary.** If both simultaneous curves
$t\mapsto(\gamma(t),\eta(t))$ and $t\mapsto(\gamma(t),\eta(-t))$
have level at most two, then every pair of integral factor
weights $a,b$ satisfies $|a|+|b|\le 2$.

**Proof.** The proposition gives the inequalities
$|a+b|\le 2$ and $|a-b|\le 2$. If $a$ and $b$ have the same
sign, $|a|+|b|=|a+b|$. If they have opposite signs,
$|a|+|b|=|a-b|$. This also covers a zero weight. $\square$

**Corollary.** Consider nonzero finite-dimensional complex representations
of the two compact factors with nonempty families of smooth $2\pi$-periodic
rotations. If their external tensor product has level at most two
on each pair of rotations in both relative orientations, every plane
weight of either factor has absolute value at most two. Either all
plane weights of both factors have absolute value at most one, or
all plane weights of at least one factor vanish.

**Proof.** Every imaginary weight is integral by periodicity. Each
plane in either factor has an eigenvalue because the factor is
nonzero and complex. Apply $|a|+|b|\le2$ to each weight together
with any weight in a plane of the opposite factor. If both factors
have a nonzero weight, each has a weight of absolute value at least
one. Fix such a weight in each factor in turn and use the same
inequality to bound all weights in the other factor by one.
$\square$

**Corollary.** If the rotation $t\mapsto(\gamma(2t),1)$ in the
external tensor product has level at most two and the second factor
is nonzero, all imaginary weights of $\gamma$ have absolute value
at most one.

**Proof.** The constant curve in the second factor gives the
tensor weight $2a$ for every first-factor weight $a$. Thus
$|2a|\le2$. $\square$

**Proposition.** Let $m$ be a smooth representation of the original
real Lie group in the units of the real matrix algebra of signature
$(p,q)$. Suppose its differential identifies the original Lie algebra
with $\mathfrak{so}(p,q)$, that $m$ intertwines the Cartan involution
with inverse transpose, and that the split Cartan and the prescribed
root have the paired coordinates of the preceding propositions. Then,
up to reversal of the parameter, the matrix image of the prescribed
rotation equals the stated pair of plane rotations for the long root
and the doubled positive plane rotation for the short root.

**Proof.** The explicit standard rank-one homomorphism is continuous
in the matrix entries, and the smoothness theorem for continuous
Lie group homomorphisms makes it smooth into the matrix units.
Differentiating its form-preservation identity gives
$X^{\mathsf T}B+BX=0$, where $B$ is the signature form and $X$ is
the image of a tangent vector. Thus its Lie differential takes values
in $\mathfrak{so}(p,q)$. The inverse of the differential of $m$
transports this rank-one Lie homomorphism to the original Lie algebra.

The identity $m(\theta(g))=m(g^{-1})^{\mathsf T}$ differentiates
to negative transpose. The standard rank-one map satisfies the same
identity with inverse transpose on its source. Hence its transported
Lie homomorphism is Cartan compatible. The upper tangent lies in the
prescribed root space by the preceding commutator identity and the
[[node:unitary_shimura.sl2_tangent_matrix|upper unipotent differential]].
The transported homomorphism is nonzero because its matrix rotation
is nontrivial. The same-root uniqueness of the normalized generators
therefore identifies the two compact generators up to sign.
[[node:unitary_shimura.lie_group_exponential|Naturality of the exponential]]
gives the asserted equality of the entire matrix curves. $\square$

**Proposition.** In the product of the two standard special orthogonal
compact factors, a common level bound on the two relative orientations
of one pair of coordinate planes extends to both orientations of
every pair. A level bound on the doubled rotation in one positive
coordinate plane extends to the doubled rotation in every positive
coordinate plane.

**Proof.** Choose special orthogonal conjugating elements independently
in the two factors. By the
[[node:unitary_shimura.type_a_compact_lie_algebra|plane conjugacy proposition]],
the two parameter signs are $u,v\in\{1,-1\}$. A target pair with
relative orientation $d\in\{1,-1\}$ is thus the conjugate of the
reference pair of relative orientation $vdu$, evaluated at $ut$.
Since $u^2=1$, its second angle is $vd t$, as required. The
[[node:unitary_shimura.compact_type_level|spectral comparison under conjugation]]
transfers the norm bound. For the doubled positive rotation, the
second component is constant, and conjugation in the positive factor
gives the same conclusion. $\square$

For an external tensor product the two reference bounds of level
two therefore imply the paired-factor weight alternatives on any
two nonempty families of coordinate planes. The doubled reference
bound of level two implies absolute weights at most one on all
positive coordinate planes.

**Corollary.** Suppose a smooth irreducible representation of the
compact product has level at most two on both relative orientations
of a reference pair. For any two nonempty families of coordinate planes,
the representation is equivalent to an external tensor product of
smooth irreducible factors. Both factors have absolute imaginary
weights at most two on the respective plane families. Either both
have absolute weights at most one or one factor has every weight
equal to zero on its family.

**Proof.** Take the
[[node:unitary_shimura.tensor_product_irreducibility|smooth irreducible factorization]].
The equivariant equivalence preserves the imaginary spectra on the
reference curves. Apply the preceding paired-plane bounds to the
external tensor product. $\square$

**Proposition.** Let $f$ be a smooth homomorphism from a connected
finite-dimensional real Lie group to a real general linear group.
If $df$ is skew adjoint for a nondegenerate matrix form $B$, then
$f$ preserves $B$ and $det f=1$.

**Proof.** For any infinitesimal matrix $X$ in the image of $df$,
the identity $BX=-X^{\mathsf T}B$ gives
$B\exp X=\exp(-X^{\mathsf T})B$. Multiplication on the left by
$\exp(X^{\mathsf T})$ yields preservation of the form by $\exp X$.
Taking determinants shows that the determinant of such an exponential
has square one. Since $\exp X=(\exp(X/2))^2$, its determinant is one.
The Lie group is generated by its exponentials, and a smooth
homomorphism commutes with the exponential. $\square$

**Proposition.** Let $artheta$ be a smooth homomorphism of a connected
finite-dimensional real Lie group to itself. Let $f$ be a smooth
matrix homomorphism such that $df(dartheta X)=-(df(X))^{\mathsf T}$
for all $X$ in the Lie algebra. Then
$f(artheta(g))=(f(g)^{-1})^{\mathsf T}$ for all $g$ in the group.

**Proof.** The two assignments are group homomorphisms. They agree on
exponentials by the differential identity and the compatibility of
transpose and inversion with matrix exponentiation. Exponentials
generate the connected group, so the identities hold everywhere.
$\square$

**Proposition.** Suppose that a matrix realization of the real identity
component has the prescribed Lie differential. A prescribed compact
root curve with image in that component has matrix equal to the
exponential of its normalized compact generator in the given Lie
coordinates. In paired type $B$ coordinates, its image in the compact
orthogonal product is a pair of unit-speed plane rotations for a long
root and a doubled rotation in the positive factor for a short root,
up to overall parameter reversal.

**Proof.** The inclusion of the real identity component induces a
Lie isomorphism. The exponential of the lifted generator maps to
the prescribed ambient curve by naturality of the exponential.
Injectivity of the inclusion identifies this lift. Applying the
matrix homomorphism gives the asserted exponential. Compare the
normalized generator in Lie coordinates with the corresponding
matrix generator. For the opposite root, negative transpose in
$\mathfrak{sl}_2$ exchanges the two root spaces and fixes the
compact generator. The root generator comparison thus applies
in either case. Exponentiation and injectivity of the compact
block inclusion give the equality of projected curves. $\square$

**Corollary.** Suppose the type $B$ rank is at least two. A family
containing a prescribed normalized curve for every root projects to
both relative orientations on one fixed pair of long-root planes
and to a doubled rotation on one fixed positive plane, up to
reversal of the parameters.

**Proof.** Fix two distinct shared coordinates $i,j$. The weights
$x_i-x_j$ and $x_i+x_j$ occur as actual roots. Their normalized
rotations have the same paired planes and the two relative
orientations. The weight $x_i$ also occurs. Its normalized rotation
uses the positive plane spanned by the unpaired coordinate and
the coordinate paired with $i$. $\square$
