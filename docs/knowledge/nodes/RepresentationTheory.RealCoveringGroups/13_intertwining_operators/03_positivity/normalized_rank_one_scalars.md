---
id: unitary_shimura.normalized_rank_one_scalars
title: Normalized rank-one intertwining operators and their scalars
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.pseudospherical_rank_one_weight_coefficients
- unitary_shimura.pseudospherical_rotation_differential
- unitary_shimura.periodic_compact_spectrum
- unitary_shimura.normalized_principal_series
- unitary_shimura.compact_coinduction_exactness
- unitary_shimura.normalized_induction_stages
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneScalarProducts
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneFourierScalars
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneEndpointWeights
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneMultiplicityScalars
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneScalarContinuation
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneMultiplicityContinuation
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneScalarFormula
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneAbsoluteWeights
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneDifferentialWeights
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneMultiplicityRestriction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPseudosphericalRankOneIntegral
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneAbsoluteMultiplicityScalars
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealRankOneIntegral
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PrincipalSeriesRankOneEvaluation
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRankOneWeights
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneAbsoluteOrdinaryScalars
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RealRankOneVectorKernels
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RealRankOneKernelDifferential
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RealRankOneLieIntertwining
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RealCoveringRankOneLieIntertwining
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRankOneMultiplicityScalars
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.StandardRankOneMultiplicityFamily
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.StandardRankOneAbsoluteScalars
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalStandardRankOneFamily
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneForbiddenWeights
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRankOneScalarFamily
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRankOneFrobenius
  declarations:
  - Langlands.RealCoveringGroups.rankOneScalarProduct
  - Langlands.RealCoveringGroups.rankOneScalarProduct_reverse
  - Langlands.RealCoveringGroups.eq_rankOneScalarProduct_of_recurrence
  - Langlands.RealCoveringGroups.rankOneScalarProduct_rational
  - Langlands.RealCoveringGroups.rankOneScalarProduct_initial_values
  - Langlands.RealCoveringGroups.centeredSineKernelMoment
  - Langlands.RealCoveringGroups.centeredSineKernelMoment_neg
  - Langlands.RealCoveringGroups.centeredSineKernelMoment_re_pos
  - Langlands.RealCoveringGroups.realSineKernelFourierMoment_outward
  - Langlands.RealCoveringGroups.realSineKernelFourierMoment_normalized
  - Langlands.RealCoveringGroups.realSineKernelFourierMoment_negative_outward
  - Langlands.RealCoveringGroups.rankOne_fourier_three_families
  - Langlands.RealCoveringGroups.rotation_weight_of_pseudospherical_endpoint
  - Langlands.RealCoveringGroups.intertwiner_rotation_weight_of_endpoint
  - Langlands.RealCoveringGroups.rankOneMultiplicityIntegral
  - Langlands.RealCoveringGroups.rankOneMultiplicityIntegral_outward
  - Langlands.RealCoveringGroups.rankOneMultiplicityIntegral_negative_outward
  - Langlands.RealCoveringGroups.rankOneMultiplicityIntegral_weight_pair
  - Langlands.RealCoveringGroups.rankOneMultiplicityIntegral_equivariant_weight_pair
  - Langlands.RealCoveringGroups.rankOneScalarProduct_meromorphic
  - Langlands.RealCoveringGroups.meromorphic_eventuallyEq_of_positive_real
  - Langlands.RealCoveringGroups.meromorphic_eq_of_positive_real
  - Langlands.RealCoveringGroups.exists_meromorphic_rankOne_fourier_ratio
  - Langlands.RealCoveringGroups.exists_meromorphic_rankOneMultiplicityIntegral
  - Langlands.RealCoveringGroups.rankOneScalarProduct_descending
  - Langlands.RealCoveringGroups.continuousAt_rankOneScalarProduct
  - Langlands.RealCoveringGroups.rotationWeightSpace
  - Langlands.RealCoveringGroups.absoluteRotationWeightSpace
  - Langlands.RealCoveringGroups.absoluteRotationWeightSubrepresentation
  - Langlands.RealCoveringGroups.rotationWeightSpace_eq_eigenspace
  - Langlands.RealCoveringGroups.absoluteRotationWeightSpace_eq_eigenspaces
  - Langlands.RealCoveringGroups.exists_intertwiningMap_extension
  - Langlands.RealCoveringGroups.exists_normalized_real_pseudospherical_rankOne_integral
  - Langlands.RealCoveringGroups.normalized_rankOne_absoluteWeight_integral
  - Langlands.RealCoveringGroups.exists_normalized_rankOne_absoluteWeight_intertwiner
  - Langlands.RealCoveringGroups.exists_original_normalized_real_rankOne_compact_integral
  - Langlands.RealCoveringGroups.normalizedPrincipalSeries_rankOne_integral_evaluation
  - Langlands.RealCoveringGroups.exists_pseudospherical_rankOne_minimal_weights
  - Langlands.RealCoveringGroups.normalized_rankOne_absoluteWeight_ordinary_value
  - Langlands.RealCoveringGroups.realSineKernel_cartan_and_root_integrals_vector
  - Langlands.RealCoveringGroups.normalizedPrincipalSeries_realSineKernel_cartan_and_upper_of_rotationAdjoint
  - Langlands.RealCoveringGroups.realSineKernel_intertwines_lieAction_of_borel_decomposition
  - Langlands.RealCoveringGroups.covering_real_rankOne_integral_intertwines_lieAction
  - Langlands.RealCoveringGroups.normalizedPrincipalSeries_rankOne_absoluteWeight_scalar
  - Langlands.RealCoveringGroups.normalizedPrincipalSeries_rankOne_meromorphic_scalar
  - Langlands.RealCoveringGroups.IsNormalizedRankOneMultiplicityFamily
  - Langlands.RealCoveringGroups.normalizedRankOneFamily_absoluteWeight_meromorphic_formula
  - Langlands.RealCoveringGroups.normalizedRankOneFamily_absoluteWeight_ordinary_formula
  - Langlands.RealCoveringGroups.normalizedStandardRankOne_absoluteWeight_scalar_formula
  - Langlands.RealCoveringGroups.isNormalizedRankOneMultiplicityFamily_of_original_integrals
  - Langlands.RealCoveringGroups.intertwiner_rotationWeight_eq_zero_of_forbidden_weight
  - Langlands.RealCoveringGroups.subsingleton_absoluteRotationMultiplicity_of_forbidden_weight
  - Langlands.RealCoveringGroups.exists_original_rankOne_intertwiner_and_scalar_continuation
  - Langlands.RealCoveringGroups.exists_normalizedPrincipalSeries_frobenius_representative
verification:
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 13.13 and equations (13.14)-(13.15), printed p. 740
---


# Normalized rank-one intertwining operators and their scalars

**Definitions.** Let $K$ be a group, let $C\subset K$ be a finite subgroup,
and let $r:\mathbb R\to K$ satisfy $r(t+u)=r(t)r(u)$ and $r(0)=1$.
Suppose that $r(\pi)\in C$ and that every $m\in C$ either commutes with
every $r(t)$ or satisfies $r(t)m=mr(-t)$ for every real $t$.
Let $(\mu,V)$ and $(\mu_0,W)$ be finite-dimensional complex representations
of $K$. Give $W$ any complex vector-space norm. For $a\in\mathbb R$, put
$$
V(a)=\{v\in V:\mu(r(t))v=e^{iat}v\text{ for all }t\in\mathbb R\},
\qquad V(\pm a)=V(a)+V(-a).
$$
The sum counts the zero-weight space only once. Define $W(a)$ similarly.
The signed conjugation condition makes $V(\pm a)$ a $C$-subrepresentation.

Fix $\kappa\in\{0,1/2,-1/2\}$ and assume $W=W(\kappa)+W(-\kappa)$.
For $s>0$ and $a\in\mathbb R$, define
$$
F_s(a)=\int_0^\pi\sin(t)^{s-1}e^{iat}\,dt,
\qquad
c_s(a)=\int_0^\pi\sin(t)^{s-1}e^{ia(t-\pi/2)}\,dt.
$$
Both integrals converge absolutely. The centered integral $c_s(\kappa)$
is nonzero. For every integer $n\geq0$, let
$$
H_n=\operatorname{Hom}_C(V(\pm(\kappa+2n)),W).
$$
The normalized compact rank-one integral on $H_n$ is
$$
(A_s\phi)(v)=c_s(\kappa)^{-1}\mu_0(r(-\pi/2))
\int_0^\pi\sin(t)^{s-1}\phi(\mu(r(t))v)\,dt.
\tag{1}
$$

A family $A(z)\in\operatorname{End}_{\mathbb C}(H_n)$ is a meromorphic
continuation of (1) if each function $z\mapsto(A(z)\phi)(v)$ is
meromorphic and the displayed equality holds for every real $s>0$.
Equality of meromorphic continuations means equality on a punctured
neighborhood of every parameter after each such evaluation. This convention
does not prescribe an ordinary value at a pole.

**Proposition.** The integral (1) is well defined on the indicated actual
multiplicity space and satisfies
$$
A_s=\left(\prod_{j=0}^{n-1}
\frac{1+\kappa+2j-s}{1+\kappa+2j+s}\right)\operatorname{id}_{H_n}.
\tag{2}
$$
It possesses a meromorphic continuation, unique in the stated sense, with
the same formula for $z$ in place of $s$. The scalar is a quotient of
polynomials with a nonzero denominator. At every ordinary continuous value
where the displayed denominators are nonzero, the meromorphic formula
gives the actual endomorphism.

For $n=0$ the scalar is $1$. If $n>0$ and $k=\kappa+2n$, formula (2) is
exactly
$$
\prod_{j=0}^{\lfloor(k-1)/2\rfloor}
\frac{k-1-2j-z}{k-1-2j+z}.
\tag{3}
$$
In particular, the starting factors in the three nonminimal weight families
are $1$ for the even integral weights, $1/2$ for $k\in3/2+2\mathbb Z_{\geq0}$,
and $3/2$ for $k\in5/2+2\mathbb Z_{\geq0}$.

**Proof.** Substitution $t\mapsto\pi-t$ gives
$c_s(-a)=c_s(a)$. For $|a|<1$, the real part of the integrand defining
$c_s(a)$ is strictly positive on $(0,\pi)$, so $\operatorname{Re}c_s(a)>0$.
Also $c_s(a)=e^{-ia\pi/2}F_s(a)$.

Integration of the derivative of $2\sin(t)^s e^{iut}$ gives
$$
(s+u)F_s(u+1)+(s-u)F_s(u-1)=0.
$$
The primitive vanishes at both endpoints; the derivative is integrable
because $s>0$. Applying this identity at $u=a+2j+1$ gives
$$
\frac{F_s(a+2n)}{F_s(a)}=
\prod_{j=0}^{n-1}\frac{1+a+2j-s}{1+a+2j+s}
\qquad(-1<a<1).
\tag{4}
$$
Applying the same identity at negative weights gives the identical ratio
on the opposite string.

Every $C$-equivariant map from $V(\pm k)$ to $W$ extends to a
$C$-equivariant map on $V$: Maschke's theorem supplies an invariant
complement. If $v\in V(\kappa+2n)$, equivariance under $r(\pi)$ forces
$\phi(v)\in W(\kappa)$; for the opposite source weight it forces
$\phi(v)\in W(-\kappa)$. For $\kappa=0$ this follows directly from
$W=W(0)$. For $\kappa=\pm1/2$, the two endpoint eigenvalues are distinct,
so the incompatible component vanishes. Evaluation of (1) on a weight
vector therefore gives $F_s(\kappa+2n)/F_s(\kappa)$ times that vector's
image. Formula (4) proves (2) on the two opposite spaces and hence on
their sum. The expression is independent of the equivariant extension,
since every rotated vector remains in $V(\pm k)$.

The finite product constructs the meromorphic continuation. To prove
uniqueness, subtract two continuations and apply the isolated-zero
principle at the accumulation point $1$ of the positive real axis.
The resulting infinite order of vanishing propagates throughout the
connected complex plane. Continuity then gives equality at ordinary
values. Reversal of the finite product gives (3), using
$\lfloor(\kappa+2n-1)/2\rfloor=n-1$. This completes the proof.

**Comparison with the original weights.** For a smooth finite-dimensional
compact representation, differentiation identifies $V(a)$ with the
eigenvalue $-a$ of the original imaginary differential. Thus $V(\pm a)$
is the pair of differential eigenspaces used in ABPTV. The original
pseudospherical level bound, the period $4\pi$, and the prescribed action
of $r(2\pi)$ imply $W=W(0)$ or $W=W(1/2)+W(-1/2)$. These minimal weights
are proved from the level condition; they are not additional scalar
assumptions.

**Theorem (original normalized rank-one integral).** In the original
covering-group setting, let $I(\delta,\nu)$ be the normalized smooth
compact-finite principal series of the inducing representation $\delta$,
realized on its pseudospherical compact extension $(\mu_0,W)$. Fix a simple
root $\alpha$, write $H_\alpha$ for its coroot, and suppose
$\nu(H_\alpha)=s>0$. The other coordinates of $\nu$ are arbitrary complex
numbers. Set $\eta=s_\alpha\nu$. There is an actual intertwiner
$$
T_s:I(\delta,\nu)\longrightarrow I(\delta,\eta)
$$
for the compact group and the full complex Lie algebra, whose compact
restriction is
$$
(T_sf)(u)=c_s(\kappa)^{-1}\mu_0(r(-\pi/2))
\int_0^\pi\sin(t)^{s-1}f(r(t)u)\,dt.
\tag{5}
$$
Here $\kappa=0$ or $1/2$ is supplied by the original pseudospherical
extension. The operator is the identity on that extension.

For each signed choice $\kappa'\in\{\kappa,-\kappa\}$, each integer
$n\geq0$, and each finite-dimensional smooth compact representation
$(\tau,U)$, the action on
$$
\operatorname{Hom}_{\widetilde M}
 (U(\pm(\kappa'+2n)),W)
$$
has a meromorphic continuation with scalar
$\prod_{j<n}(1+\kappa'+2j-z)/(1+\kappa'+2j+z)$.
Every map in this actual multiplicity space extends to a Cartan map on
$U$, and every such map has an original principal-series Frobenius
representative. If $F:U\to I(\delta,\nu)$ is such a representative, its
composition with $T_s$, evaluated at the identity, gives exactly the
stated action on the restricted map. The meromorphic continuation is
unique after every evaluation, on punctured neighborhoods of all complex
parameters.

**Proof.** Literal compact restriction identifies the original principal
series with the existing smooth compact-finite equivariant functions.
The endpoint and signed conjugation conditions prove that (5) preserves
the original inducing covariance. The centered moment is nonzero, and
the inducing weight calculation proves the normalization on $\mu_0$.

Let $F(t)=f(r(t))$. The actual original principal-series differential
gives the two rank-one expressions
$$
(s+1)\cos(2t)F(t)+\sin(2t)F'(t),\qquad
\frac{s+1}{2}\sin(2t)F(t)+\sin(t)^2F'(t).
$$
Their integrals against $\sin(t)^{s-1}$ are respectively
$(1-s)\int\sin(t)^{s-1}F(t)\,dt$ and zero. The identities follow by
differentiating $2\sin(t)^s\cos(t)F(t)$ and $\sin(t)^{s+1}F(t)$;
the primitives vanish at both endpoints. They hold for vector-valued
coefficients by finite-dimensional coordinate evaluation.

The prescribed root geometry decomposes the Borel tangent space into the
rank-one Cartan and positive-root directions, the Cartan kernel of
$\alpha$, and the remaining positive root spaces. The reflected
parameters agree on the Cartan kernel. Rotation fixes that kernel and
preserves the remaining positive root spaces, on which the inducing
differential vanishes. The Borel intertwining criterion therefore gives
full complex Lie intertwining. Compact equivariance and the tangent sum
$\mathfrak g=\mathfrak b+\mathfrak k$ are retained throughout this
comparison.

Compact Frobenius reciprocity is evaluation at the identity in the
original principal-series functions. Its inverse represents every Cartan
map, with compact orbit $u\mapsto\Phi(\tau(u)v)$. Substitution in (5)
gives exactly (1). The scalar proposition, applied to both signed minimal
weights, now constructs the asserted meromorphic continuation and proves
its uniqueness. This completes the proof.

**Corollary.** For the standard meromorphic simple-root
family fixed before (13.8), the action on every actual absolute-weight
multiplicity space is $1$ at $k=0$ or $1/2$, and is (3) at every remaining
nonzero summand with $k\geq3/2$. The initial constants in the even integral
family and the families $3/2+2\mathbb Z_{\geq0}$ and
$5/2+2\mathbb Z_{\geq0}$ are $1$, $1/2$, and $3/2$, respectively.
The equalities are identities
of rational functions. At ordinary continuous values with nonzero
displayed denominators, they give the actual operators.

**Proof.** On the full compact Cartan multiplicity space, the standard
family is characterized by meromorphy after evaluation and continuation
of the normalized original integral. The preceding theorem supplies the
original joint integral and its Frobenius comparison, rather than
assuming a scalar action. The meromorphic identity principle identifies
the restriction of this full family with the constructed continuation
on each absolute-weight summand. Maschke's theorem ensures that this
identification applies to every map on the summand. Reversal of the
finite product gives exactly (3), including its floor bound. The empty
products give the two minimal values.

Finally, an equivariant map from a source weight $k$ can be nonzero only
if its endpoint character agrees with one of the minimal target
characters. If neither congruence $k\in\kappa+2\mathbb Z$ nor
$k\in-\kappa+2\mathbb Z$ holds, the actual absolute-weight multiplicity
space is zero. This accounts for all excluded half-integral weights.
This completes the proof.
