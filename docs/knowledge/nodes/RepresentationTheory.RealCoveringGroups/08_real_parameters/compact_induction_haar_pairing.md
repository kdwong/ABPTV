---
id: unitary_shimura.compact_induction_haar_pairing
title: The Haar Pairing in Compact Induction
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.smooth_locally_finite_part
- unitary_shimura.invariant_hermitian_forms
- unitary_shimura.hermitian_quotient
- unitary_shimura.compact_coinduction_exactness
- unitary_shimura.normalized_parabolic_inducing_action
- unitary_shimura.lie_group_exponential
- unitary_shimura.compact_adjoint_variation
- unitary_shimura.cocharacter_conjugation
- unitary_shimura.imaginary_levi_cartan
- unitary_shimura.central_double_cover_definition
- unitary_shimura.cartan_involutions
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactInductionHaarPairing
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactInductionHaarHermitianForm
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalNormalizedInducingDuality
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviBorelTrace
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPrincipalSeriesHaarDuality
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviPrincipalSeriesHaar
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviCompactMultiplicity
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactHaarTranslationDerivative
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedParabolicHermitianForm
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteOrbitObservation
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteOrbitSesquilinear
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactPeakIntegral
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactFiniteInvariantInnerProduct
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactHermitianSignSubspaces
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactScalarMatrixCoefficients
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoinductionNonzero
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactFaithfulPeak
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.FaithfulCompactCoverRepresentation
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactInductionHaarSign
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactInductionReflectsUnitarity
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantHermitianSignReflection
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactAdjointDerivative
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactHaarInvariance
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicComplementTrace
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicNormalizationDeterminant
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCartanTraceComparison
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCartanRootTrace
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicRootSumTrace
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalParabolicModularDifferential
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringParabolicNormalization
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactOrthogonalSplit
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactHaarMeasure
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactPreservesUnitarity
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalParabolicPreservesUnitarity
  declarations:
  - Langlands.RealCoveringGroups.exists_compactInductionHaarPairing
  - Langlands.RealCoveringGroups.exists_invariant_compactInductionHaarPairing_of_divergence
  - Langlands.RealCoveringGroups.compactInducedValue_sesquilinear_exp_derivative
  - Langlands.RealCoveringGroups.exists_compactInductionHaarHermitianForm
  - Langlands.RealCoveringGroups.exists_invariant_compactInductionHaarHermitianForm_of_divergence
  - Langlands.RealCoveringGroups.exists_invariant_compactInductionHaarHermitianForm_of_mixed_divergence
  - Langlands.RealCoveringGroups.normalizedInducingRepresentation_mfderiv_one_pair_negConj
  - Langlands.RealCoveringGroups.originalBorel_logarithmic_root_sum_eq_trace_ad
  - Langlands.RealCoveringGroups.originalLeviBorel_restricted_logarithmic_root_sum_eq_trace_ad
  - Langlands.RealCoveringGroups.originalBorel_normalizedInducing_pair_eq_trace_ad
  - Langlands.RealCoveringGroups.exists_common_compact_normalizedPrincipalSeries_actions
  - Langlands.RealCoveringGroups.exists_original_normalizedPrincipalSeries_mixed_haar
  - Langlands.RealCoveringGroups.exists_originalLevi_normalizedPrincipalSeries_mixed_haar
  - Langlands.RealCoveringGroups.exists_originalLevi_normalizedPrincipalSeries_mixed_haar_and_compact_actions
  - Langlands.RealCoveringGroups.finrank_originalLevi_compactType_common_realization
  - Langlands.RealCoveringGroups.integral_leftTranslation_derivative_eq_zero
  - Langlands.RealCoveringGroups.integral_leftTranslation_product_derivative_eq_zero
  - Langlands.RealCoveringGroups.normalizedParabolicInducingLieAction_inner_add
  - Langlands.RealCoveringGroups.normalizedParabolicInducingLieAction_sesquilinear_add
  - Langlands.RealCoveringGroups.smoothLocallyFiniteOrbit_linearMap_exp_derivative
  - Langlands.RealCoveringGroups.smoothLocallyFiniteOrbit_sesquilinear_exp_derivative
  - Langlands.RealCoveringGroups.exists_integral_pow_mul_pos_of_peak
  - Langlands.RealCoveringGroups.exists_invariantInnerProduct_of_smoothFinite_compact
  - Langlands.RealCoveringGroups.exists_negativeDefinite_subrepresentation_of_inner_invariant
  - Langlands.RealCoveringGroups.trivialCoinducedScalar
  - Langlands.RealCoveringGroups.matrixCoefficient_mem_smoothLocallyFinitePart_trivialCoinduced
  - Langlands.RealCoveringGroups.mul_mem_smoothLocallyFinitePart_trivialCoinduced
  - Langlands.RealCoveringGroups.pow_mem_smoothLocallyFinitePart_trivialCoinduced
  - Langlands.RealCoveringGroups.exists_smoothCompactCoinduced_eval_ne_zero_of_peak
  - Langlands.RealCoveringGroups.isSmoothFiniteRepresentation_dual_of_lieGroup
  - Langlands.RealCoveringGroups.exists_smoothCompactScalar_peak_of_faithful_unitary
  - Langlands.RealCoveringGroups.exists_smoothCompactScalar_peak_of_faithful
  - Langlands.RealCoveringGroups.injective_prod_pullback_of_genuine
  - Langlands.RealCoveringGroups.isSmoothFiniteRepresentation_prod_of_smooth
  - Langlands.RealCoveringGroups.exists_negative_compactInductionHaar_diagonal_of_negative
  - Langlands.RealCoveringGroups.compactInductionHaar_diagonal_detects_signs
  - Langlands.RealCoveringGroups.isUnitarizable_of_compactInductionHaarHermitianForm_of_peak
  - Langlands.RealCoveringGroups.compactAdjoint_linearMap_exp_derivative
  - Langlands.RealCoveringGroups.exists_invariant_compactInductionHaarPairing_of_adjoint_split
  - Langlands.RealCoveringGroups.exists_invariant_compactInductionHaarHermitianForm_of_adjoint_split
  - Langlands.RealCoveringGroups.exists_invariant_compactInductionHaarHermitianForm_of_mixed_adjoint_split
  - Langlands.RealCoveringGroups.exists_invariantHaarPairing_parabolicCompact_of_mixed
  - Langlands.RealCoveringGroups.imaginaryLevi_adjoint_trace_and_compact_invariant_form
  - Langlands.RealCoveringGroups.originalLevi_adjoint_trace_and_compact_invariant_form
  - Langlands.RealCoveringGroups.exists_invariantHaarHermitianForm_normalizedParabolicCompact_of_cartanInvolution
  - Langlands.RealCoveringGroups.exists_invariantHaarHermitianForm_originalNormalizedParabolicCompactLieAction
  - Langlands.RealCoveringGroups.isUnitarizable_of_invariantHermitianForm_of_detected_signs
  - Langlands.RealCoveringGroups.neg_trace_adjoint_parabolicComplement
  - Langlands.RealCoveringGroups.sum_parabolicComplement_bracket_coeff_eq_neg_trace
  - Langlands.RealCoveringGroups.two_re_scalarCharacterLieDifferential_eq_matrixTrace
  - Langlands.RealCoveringGroups.two_re_halfModularCharacter_differential_eq_matrixTrace
  - Langlands.RealCoveringGroups.two_re_halfModularCharacter_differential_eq_of_modular_exp
  - Langlands.RealCoveringGroups.realLieCharacter_eq_trace_ad_of_cartan_root_span
  - Langlands.RealCoveringGroups.trace_ad_eq_sum_of_lifted_eigenspaces
  - Langlands.RealCoveringGroups.trace_ad_eq_sum_selected_roots
  - Langlands.RealCoveringGroups.sum_roots_of_imaginary_parameter_zero
  - Langlands.RealCoveringGroups.trace_ad_eq_positive_imaginary_root_sum
  - Langlands.RealCoveringGroups.originalParabolic_halfModularDifferential_on_cartan
  - Langlands.RealCoveringGroups.originalParabolic_two_re_halfModularDifferential_eq_trace_ad
  - Langlands.RealCoveringGroups.two_re_halfModularCharacter_differential_eq_trace_ad_of_doubleCover
  - Langlands.RealCoveringGroups.two_re_halfModularCharacter_differential_eq_trace_ad_coverPreimage
  - Langlands.RealCoveringGroups.trace_eq_zero_of_bilinForm_skew
  - Langlands.RealCoveringGroups.exists_parabolicCompactSplittings_of_invariant_form
  - Langlands.RealCoveringGroups.exists_cartanFixed_invariant_form_and_adjoint_traces
  - Langlands.RealCoveringGroups.isMulRightInvariant_haar_of_compact
  - Langlands.RealCoveringGroups.isUnitarizable_normalizedParabolicCompact_of_cartanInvolution
  - Langlands.RealCoveringGroups.exists_unitarizable_originalNormalizedParabolicCompactLieAction
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 8, preservation of unitarizability in normalized parabolic induction
---

# The Haar Pairing in Compact Induction

**Lemma.** The left Haar measure on a second-countable compact
Hausdorff group is right invariant.

**Proof.** The pushforward by right translation is the original
Haar measure multiplied by the value of the modular character.
The pushforward has the same total mass, and that mass is finite
and positive. Hence the scalar is one. $\square$

**Proposition.** Let $K$ be a compact Lie group with a finite right
Haar measure $\mu$ that gives positive measure to every nonempty
open set. Let $i\colon C\to K$ be a group homomorphism and let
$V$ be a complex inner product space with a representation $\sigma$
of $C$. Let $T$ be the smooth locally finite part for right
translation of the space of functions $v\colon K\to V$ satisfying
$v(i(c)k)=\sigma(c)v(k)$ for all $c\in C$ and $k\in K$. Then the
formula
$$
\langle v,w\rangle_T=\int_K \langle v(k),w(k)\rangle_V\,d\mu(k)
$$
defines a positive definite, $K$-invariant Hermitian form on $T$.

**Proof.** For $v\in T$, the function $k\mapsto v(k)$ is evaluation
at the identity of the right translate of $v$ by $k$. This orbit
map lies in a finite-dimensional smooth subrepresentation.
Evaluation is a linear map from that subrepresentation to $V$,
so $k\mapsto v(k)$ is smooth. Thus the scalar integrands are
continuous and integrable. Their sesquilinearity and Hermitian
symmetry pass to the integral. If $v\ne0$, there is a point at
which $\langle v(k),v(k)\rangle_V>0$. Continuity and positivity
of the measure on nonempty open sets give $\langle v,v\rangle_T>0$.
Right invariance of $\mu$ gives invariance under the right action
of $K$. $\square$

**Proposition.** Let $K$ be a compact topological group with a
finite left Haar measure $\mu$, let $c\colon\mathbb R\to K$ be a
curve, and let $f\colon K\to\mathbb C$ be continuous. Suppose
that the derivative
$$
D(t,k)=\left.\frac{d}{ds}\right|_{s=t} f(c(s)k)
$$
exists for every $(t,k)$ and is jointly continuous. Then
$\int_K D(0,k)\,d\mu(k)=0$.

**Proof.** Left invariance makes
$t\mapsto\int_K f(c(t)k)\,d\mu(k)$ constant. Joint continuity
bounds $D$ on the product of a compact interval about zero and
$K$. This constant bound is integrable. Differentiating under
the integral at zero yields the result. $\square$

**Corollary.** Suppose $c$ is continuous and $c(0)=1$. Let $a,f$
both satisfy the hypotheses of the preceding proposition, and
denote their derivatives along $c$ by $D_a,D_f$, respectively.
Then
$$
\int_K \big(D_a(0,k)f(k)+a(k)D_f(0,k)\big)\,d\mu(k)=0.
$$

**Proof.** The product rule gives a jointly continuous derivative
for the product $af$. Apply the proposition and use $c(0)=1$.
$\square$

**Proposition.** Let $p\colon P\to L$ be a smooth homomorphism of
real Lie groups, let $\chi\colon P\to\mathbb C^\times$ be a smooth
character, and let $d\sigma$ be a complex Lie algebra action of
the complexification of $\operatorname{Lie}(L)$ on a complex vector
space $V$. Let $h$ be a conjugate-first sesquilinear form on $V$.
Suppose that $h(d\sigma(Y)v,w)+h(v,d\sigma(Y)w)=0$ for all
$Y\in\operatorname{Lie}(L)$ and $v,w\in V$. Let $D$ be the
[[node:unitary_shimura.normalized_parabolic_inducing_action|normalized inducing differential]].
Then, for all $X\in\operatorname{Lie}(P)$ and $v,w\in V$,
$$
h(D(X)v,w)+h(v,D(X)w)=2\operatorname{Re}(d\chi(X))h(v,w).
$$

**Proof.** The terms containing $d\sigma(dp(X))$ cancel by
the assumed invariance. The scalar terms contribute
$\big(\overline{d\chi(X)}+d\chi(X)\big)h(v,w)$, since $h$ is
conjugate-linear in its first argument. $\square$

**Proposition.** Let $\pi$ be a smooth locally finite complex
representation of a finite-dimensional real Lie group $K$ on
$W$, let $\ell\colon W\to V$ be a complex linear map to a
complex normed space, and fix $v\in W$ and $Z\in\operatorname{Lie}(K)$.
Then $D(k)=\ell(d\pi(Z)\pi(k)v)$ is continuous and
$$
\left.\frac{d}{ds}\right|_{s=t}\ell(\pi(\exp(sZ)k)v)
=D(\exp(tZ)k)
$$
for every $t\in\mathbb R$ and $k\in K$.

**Proof.** On a finite-dimensional smooth invariant subspace
containing $v$, the map $\ell$ is continuous for any norm.
Apply the chain rule to its composition with the orbit of
$\pi(k)v$ along the exponential. The derivative at zero is the
evaluation of the compact differential. The one-parameter law
$\exp(sZ)=\exp((s-t)Z)\exp(tZ)$ proves the formula at $t$.
On the same finite-dimensional subspace, the operator $d\pi(Z)$
preserves the subspace, so the smooth orbit map followed by
$\ell\circ d\pi(Z)$ is continuous. $\square$

**Proposition.** Let $\pi$ be a smooth locally finite complex
representation of a finite-dimensional real Lie group $K$ on $W$,
and let $b$ be a conjugate-first sesquilinear form on $W$. For
$v,w\in W$ and $Z\in\operatorname{Lie}(K)$, put
$$
\begin{aligned}
f(k)&=b(\pi(k)v,\pi(k)w),\\
D(k)&=b(d\pi(Z)\pi(k)v,\pi(k)w)
      +b(\pi(k)v,d\pi(Z)\pi(k)w).
\end{aligned}
$$
Then $f$ and $D$ are continuous, and for all $k\in K$ and $t\in\mathbb R$,
$$
\left.\frac{d}{ds}\right|_{s=t} f(\exp(sZ)k)=D(\exp(tZ)k).
$$

**Proof.** Take the sum of two finite-dimensional smooth invariant
subspaces containing $v$ and $w$, respectively. The restriction of $b$
to this sum is a continuous real bilinear form. The group action and
$d\pi(Z)$ preserve the sum. Continuity and the derivative formula
follow from the finite-dimensional orbit maps and the product rule
for a real bilinear form. $\square$

**Lemma.** Let $X$ be a compact topological space, and let $\mu$ be a
finite Borel measure positive on every nonempty open set. Fix $x_0\in X$.
Let $q,f\colon X\to\mathbb R$ be continuous. Suppose $q\ge 0$,
$q(x_0)=1$, $q(x)<1$ for all $x\ne x_0$, and $f(x_0)>0$.
Then there is an integer $n\ge 0$ such that
$$
\int_X q(x)^n f(x)\,d\mu(x)>0.
$$

**Proof.** Put $\delta=f(x_0)/2$. Compactness gives $0\le a<1$ with
$q\le a$ on $\{f\le\delta\}$. If this set is empty, take $a=0$.
Choose $a<b<1$ and set $U=\{q>b,\ f>\delta\}$. The set $U$ is open
and contains $x_0$. Choose $M\ge 0$ with $f\ge -M$ on $X$.
On $U$ the integrand is at least $b^n\delta$. At each point
outside $U$ where $f<0$, it is at least $-a^n M$.
Consequently its integral is bounded below by
$$
b^n\delta\mu(U)-a^n M\mu(X).
$$
This bound is positive for all sufficiently large $n$ because
$a/b<1$ and $\delta\mu(U)>0$. $\square$

For a smooth homomorphism $u\colon K\to G$, fix
$X\in\operatorname{Lie}(G)$, $Z\in\operatorname{Lie}(K)$, and a real
linear functional $\lambda$ on $\operatorname{Lie}(G)$. Under the
[[node:unitary_shimura.compact_adjoint_variation|smooth realization with injective differential]],
the functions $a(k)=\lambda(\operatorname{Ad}(u(k))X)$ and
$D(k)=\lambda([du(Z),\operatorname{Ad}(u(k))X])$ are continuous.
The derivative of $a(\exp(sZ)k)$ at $s=t$ equals $D(\exp(tZ)k)$.
Indeed the adjoint derivative at zero is the bracket with $du(Z)$,
and the one-parameter law reduces differentiation at $t$ to
differentiation at zero with $\exp(tZ)k$ in place of $k$.

**Proposition.** Let $\mathfrak g$ and $\mathfrak k$ be finite-dimensional
real Lie algebras, with $\mathfrak k$ included in $\mathfrak g$. Let
$\mathfrak p\subseteq\mathfrak g$ be a Lie subalgebra, and let
$\mathfrak g=\mathfrak p\oplus W$ and $\mathfrak k=N\oplus W$ be
vector space decompositions whose projections onto $W$ agree on
$\mathfrak k$. Write $r_W\colon\mathfrak g\to W$ for this projection
and $r_N\colon\mathfrak k\to N$ for the compact projection onto $N$.
Suppose all adjoint endomorphisms of $\mathfrak g$ and $\mathfrak k$
have trace zero and $r_N[Z,N]=0$ for every $Z\in W$. Then for all
$Y\in\mathfrak p$ and $Z\in W$,
$$
-\operatorname{tr}_{W}\!\left(r_W\operatorname{ad}(Y+Z)|_{W}\right)
=\operatorname{tr}_{\mathfrak p}\operatorname{ad}_{\mathfrak p}(Y).
$$
For a basis $(e_j)_j$ of $W$ with dual coordinates $e_j^*$ and
any $X\in\mathfrak g$, one also has
$$
\sum_j e_j^*(r_W[e_j,X])
=-\operatorname{tr}_{W}\!\left(r_W\operatorname{ad}(X)|_W\right).
$$

**Proof.** The trace of an endomorphism in a direct sum is the
sum of the traces of its diagonal blocks. On $\mathfrak g$, the
$\mathfrak p$ block of $\operatorname{ad}(Y)$ is the adjoint
endomorphism of $\mathfrak p$, since $Y$ preserves $\mathfrak p$.
The $W$ block therefore has its negative trace. On $\mathfrak k$,
the $N$ block of $\operatorname{ad}(Z)$ is zero by hypothesis.
Its $W$ block has trace zero and agrees with the compressed
operator from $\mathfrak g$. This proves the first formula.
The second formula is the sum of the diagonal entries of
$-r_W\operatorname{ad}(X)|_W$ in the basis $(e_j)_j$. $\square$

**Proposition.** Let $\chi\colon P\to\mathbb C^\times$ be a smooth
character of a finite-dimensional real Lie group and let
$\rho\colon P\to\operatorname{GL}_n(\mathbb C)$ be a smooth representation.
If $|\chi(p)|^2=|\det\rho(p)|$ for every $p\in P$, then
$$
2\operatorname{Re}d\chi(X)
=\operatorname{Re}\operatorname{tr}(d\rho(X))
\qquad (X\in\operatorname{Lie}(P)).
$$

**Proof.** At $p=\exp(X)$, the character is $\exp(d\chi(X))$ and
the determinant is $\exp(\operatorname{tr}(d\rho(X)))$. Taking
the logarithms of their absolute values gives the identity. $\square$

For the actual half-modular character, its squared absolute value
is the Haar modular character. Hence the same formula applies
whenever the Haar modular character is the absolute determinant
of $\rho$.

**Lemma.** Let $P$ be a finite-dimensional real Lie group with smooth
positive half-modular character $\chi_P$ and Haar modular character
$\Delta_P$. For $X\in\operatorname{Lie}(P)$ and $b\in\mathbb R$,
if $\Delta_P(\exp X)=e^b$, then $2\operatorname{Re}d\chi_P(X)=b$.

**Proof.** Naturality of the exponential gives
$\chi_P(\exp X)=\exp(d\chi_P(X))$. Its squared absolute value
is both $e^b$ and $\exp(2\operatorname{Re}d\chi_P(X))$.
Injectivity of the real exponential gives the identity. $\square$

**Lemma.** Let $f\colon\mathfrak p\to\mathfrak g$ be an injective
homomorphism of finite-dimensional real Lie algebras. Let
$\mathfrak a\subseteq\mathfrak g$ be a Lie subalgebra and suppose
$$
f(\mathfrak p)=\mathfrak a+\sum_{j\in J}R_j,
\qquad [H,y]=\alpha_j(H)y
\quad (H\in\mathfrak a,\ y\in R_j),
$$
where $J$ is a finite set, $R_j$ is a linear subspace of $\mathfrak g$,
and $\alpha_j\colon\mathfrak a\to\mathbb R$ is a nonzero linear
form for each $j\in J$. Let $D\colon\mathfrak p\to\mathbb R$ be
linear with $D([\mathfrak p,\mathfrak p])=0$. If
$D(X)=\operatorname{tr}(\operatorname{ad}_{\mathfrak p}X)$
for every $X\in f^{-1}(\mathfrak a)$, the equality holds for every
$X\in\mathfrak p$.

**Proof.** The difference of the two linear forms vanishes on
brackets because the trace of a commutator is zero. For $j\in J$,
choose $H\in\mathfrak a$ with $\alpha_j(H)\ne0$ and lift $H$ to
$Z\in\mathfrak p$. For each $Y\in f^{-1}(R_j)$, injectivity of
$f$ gives $[Z,Y]=\alpha_j(H)Y$. Thus the difference also vanishes on
$f^{-1}(R_j)$. The asserted spanning equality completes the proof.
$\square$

**Lemma.** Let $f\colon\mathfrak p\to\mathfrak g$ be an injective
homomorphism of finite-dimensional real Lie algebras. Let $(R_j)_{j\in J}$
be a finite family of subspaces of $\mathfrak g$ whose direct sum is
$f(\mathfrak p)$. Suppose $X\in\mathfrak p$ and for each $j\in J$
there is a scalar $b_j\in\mathbb R$ such that $[f(X),y]=b_j y$ for
every $y\in R_j$. Then
$$
\operatorname{tr}(\operatorname{ad}_{\mathfrak p}X)
=\sum_{j\in J}b_j\dim R_j.
$$

**Proof.** The inverse images $f^{-1}(R_j)$ form a direct sum
decomposition of $\mathfrak p$. On each summand the operator
$\operatorname{ad}_{\mathfrak p}X$ acts by $b_j$, by injectivity
of $f$. The restriction of $f$ gives an isomorphism of that summand
with $R_j$. Summing the traces gives the formula. $\square$

**Corollary.** Let $\mathfrak g$ be a split real semisimple Lie
algebra with split Cartan subalgebra $\mathfrak a$ and root system
$\Phi$. Let $f\colon\mathfrak p\to\mathfrak g$ be an injective
homomorphism of finite-dimensional real Lie algebras, and suppose
$$
f(\mathfrak p)=\mathfrak a\oplus\bigoplus_{\alpha\in S}\mathfrak g_\alpha
$$
for a subset $S\subseteq\Phi$. For every $X\in\mathfrak p$ with
$f(X)\in\mathfrak a$, one has
$$
\operatorname{tr}(\operatorname{ad}_{\mathfrak p}X)
=\sum_{\alpha\in S}\alpha(f(X)).
$$

**Proof.** The adjoint action of $f(X)$ on $\mathfrak a$ is zero.
For each $\alpha\in S$, the root space $\mathfrak g_\alpha$ is
one-dimensional and $f(X)$ acts there by $\alpha(f(X))$. The
preceding lemma therefore gives the identity. $\square$

**Corollary.** Let $\nu\colon\mathfrak a\to\mathbb C$ be real linear.
For each root $\alpha$, write $\alpha^\vee\in\mathfrak a$ for its
coroot. The roots with $\operatorname{Im}\nu(\alpha^\vee)=0$
have sum zero as linear forms on $\mathfrak a$.

**Proof.** The indicated set is invariant under $\alpha\mapsto-\alpha$
because $(-\alpha)^\vee=-\alpha^\vee$. Its sum is therefore equal to
its negative. $\square$

**Corollary.** Suppose the image of $f\colon\mathfrak p\to\mathfrak g$
is the direct sum of $\mathfrak a$ and the root spaces for
$\operatorname{Im}\nu(\alpha^\vee)\geq0$. For each $X\in\mathfrak p$
with $f(X)\in\mathfrak a$,
$$
\operatorname{tr}(\operatorname{ad}_{\mathfrak p}X)
=\sum_{\operatorname{Im}\nu(\alpha^\vee)>0}\alpha(f(X)).
$$

**Proof.** Apply the Cartan trace formula to the set of roots for
which $\operatorname{Im}\nu(\alpha^\vee)\geq0$. Partition this set
according to whether the inequality is strict or an equality. The
preceding corollary gives zero for the contribution from equality.
$\square$

**Proposition.** Consider the original real parabolic $P$ in the
[[node:unitary_shimura.cocharacter_conjugation|split extension]]
by the imaginary-parameter Levi. Write $f\colon P\to G$ for the
inclusion on real points and $\mathfrak a$ for the split Cartan
subalgebra of $\operatorname{Lie}(G)$. Suppose the radical has the
specified differential image given by the root spaces for
$\operatorname{Im}\nu(\alpha^\vee)>0$. Let $\chi_P$ be the positive
half-modular character. For all $X\in\operatorname{Lie}(P)$ with
$df(X)\in\mathfrak a$,
$$
2\operatorname{Re}d\chi_P(X)=
\sum_{\operatorname{Im}\nu(\alpha^\vee)>0}\alpha(df(X)).
$$

**Proof.** Put $Y=df(X)$. The split-extension formula computes
$\Delta_P$ at the point of $P$ obtained from the Levi lift of
$\exp_G Y$. By naturality of the exponential and injectivity of $f$,
this point is $\exp_P X$. The formula gives the exponential of the
displayed root sum. The lemma on $d\chi_P$ then gives the result.
$\square$

**Corollary.** In the preceding proposition, suppose the algebraic
Levi is the centralizer of the exponential of the Cartan element
corresponding to $\operatorname{Im}\nu$ by the Killing form. Write
$\mathfrak p=\operatorname{Lie}(P)$. Then for every $X\in\mathfrak p$,
$$
2\operatorname{Re}d\chi_P(X)
=\operatorname{tr}(\operatorname{ad}_{\mathfrak p}X).
$$

**Proof.** The differential of the inclusion $P\to G$ is injective.
The split specialization expresses its image as the sum of the
Levi image and the radical image. The
[[node:unitary_shimura.imaginary_levi_cartan|Lie centralizer formula]]
identifies the Levi image with the Cartan subalgebra and the root
spaces for $\operatorname{Im}\nu(\alpha^\vee)=0$. Together with the
radical image, this gives the Cartan subalgebra and all root spaces
for $\operatorname{Im}\nu(\alpha^\vee)\geq0$. The preceding formulas
agree on the inverse image of the Cartan. Both linear forms vanish
on brackets, since $d\chi_P$ is a Lie homomorphism to an abelian Lie
algebra and the trace of a commutator is zero. The extension lemma
therefore gives the identity on $\mathfrak p$. $\square$

**Corollary.** Let $q\colon\widetilde P\to P$ be a central double
covering of second-countable finite-dimensional real Lie groups,
and suppose $q$ is a local diffeomorphism. If
$2\operatorname{Re}d\chi_P=\operatorname{tr}(\operatorname{ad}_{\mathfrak p})$,
then
$$
2\operatorname{Re}d\chi_{\widetilde P}(X)
=\operatorname{tr}(\operatorname{ad}_{\operatorname{Lie}(\widetilde P)}X)
\qquad (X\in\operatorname{Lie}(\widetilde P)).
$$
This applies to the [[node:unitary_shimura.central_double_cover_definition|restriction of a central double covering]]
over $P$, with the Lie structure on the inverse image obtained by
pulling back the atlas of $P$.

**Proof.** The half-modular character on $\widetilde P$ is
$\chi_P\circ q$. The chain rule identifies its differential with
$d\chi_P\circ dq$. Since $dq$ is a Lie algebra isomorphism, it
conjugates the adjoint operator of $X$ to that of $dq(X)$.
The trace identity follows. $\square$

**Lemma.** Let $A$ be an endomorphism of a finite-dimensional real
vector space $V$. Suppose there is a nondegenerate bilinear form
$B$ on $V$ such that $B(Ax,y)=-B(x,Ay)$ for all $x,y\in V$.
Then $\operatorname{tr}A=0$.

**Proof.** The isomorphism $V\to V^*$ induced by $B$ conjugates
$A$ to the negative transpose of $A$. Thus
$\operatorname{tr}A=-\operatorname{tr}A$. $\square$

**Proposition.** Let $\mathfrak p$ and $\mathfrak k$ be Lie
subalgebras of a finite-dimensional real Lie algebra $\mathfrak g$
with $\mathfrak g=\mathfrak p+\mathfrak k$. Suppose
$\mathfrak k$ has a positive definite symmetric bilinear form
$B$ for which every adjoint operator is skew. Put
$\mathfrak c=\mathfrak p\cap\mathfrak k$ and let $W$ be the
$B$-orthogonal complement of $\mathfrak c$ in $\mathfrak k$.
Then
$$
\mathfrak g=\mathfrak p\oplus W,qquad
\mathfrak k=\mathfrak c\oplus W,qquad
[W,\mathfrak c]\subseteq W.
$$
The two projections to $W$ agree on $\mathfrak k$.
If $\mathfrak g$ is semisimple and $\mathfrak k$ lies in the fixed
Lie subalgebra of a [[node:unitary_shimura.cartan_involutions|Cartan involution]],
the negative restriction of the Killing form can be taken as $B$.
The adjoint operators of both Lie algebras then have trace zero.

**Proof.** Positive definiteness gives the orthogonal direct sum
in $\mathfrak k$. Since $\mathfrak c\subseteq\mathfrak p$, one has
$\mathfrak g=\mathfrak p+W$ and $\mathfrak p\cap W=0$.
The decomposition of a vector of $\mathfrak k$ therefore gives
its $W$ component in both sums. For $Y,Z\in\mathfrak c$ and
$w\in W$, skewness gives
$B(Z,[Y,w])=-B([Y,Z],w)=0$. Hence $[Y,w]\in W$.
For a Cartan involution, its defining positive form restricts
on fixed vectors to the negative Killing form. Invariance of the
Killing form gives skewness of the adjoint operators on both
spaces. Both forms are nondegenerate, so the preceding lemma
gives the trace assertions. $\square$

**Proposition.** Let $T$, $V$, and the pairing be as in the first
proposition, and suppose $\mu$ is also left invariant. Let $J$ be a
finite set and for every $j\in J$ let $c_j\colon\mathbb R\to K$ be a
continuous curve with $c_j(0)=1$. Suppose each inducing function
$v\in T$ has a jointly continuous derivative
$\partial_jv(t,k)$ of $s\mapsto v(c_j(s)k)$ at $s=t$.
For each real tangent direction $X$, suppose $A(X)$ acts on $T$
by the pointwise formula
$$
(A(X)v)(k)=D_X(k)v(k)+\sum_{j\in J}a_{X,j}(k)\,\partial_jv(0,k),
$$
where $D_X(k)$ is a complex linear endomorphism of $V$ and
$a_{X,j}\colon K\to\mathbb R$ is continuous. Suppose each coefficient
has a jointly continuous derivative $\partial_j a_{X,j}(t,k)$
along the same translations. Suppose that, for every $X$, $k$,
and $u,w\in V$,
$$
\langle D_X(k)u,w\rangle_V+\langle u,D_X(k)w\rangle_V
=\left(\sum_{j\in J}\partial_j a_{X,j}(0,k)\right)\langle u,w\rangle_V .
$$
Then the Haar pairing is infinitesimally invariant under $A$.

**Proof.** Fix $X$ and $v,w\in T$ and write
$f(k)=\langle v(k),w(k)\rangle_V$. The inner product derivative
along the real curves is given by the product rule. Because the
coefficients are real, the pointwise sum of the two infinitesimal
pairings equals
$$
\sum_{j\in J}\big((\partial_j a_{X,j})(0,k)f(k)+
a_{X,j}(k)(\partial_jf)(0,k)\big).
$$
Integration by parts annihilates each summand. Thus
$\langle A(X)v,w\rangle_T+\langle v,A(X)w\rangle_T=0$. $\square$


**Proposition.** In the preceding proposition let $A_1$ and $A_2$ act on the
same compact realization. Suppose their pointwise formulas have the same
compact derivative term, with coefficient endomorphisms $D_{1,X}(k)$ and
$D_{2,X}(k)$, respectively. If
$$
\langle D_{1,X}(k)u,w\rangle_V+\langle u,D_{2,X}(k)w\rangle_V
=\left(\sum_{j\in J}\partial_j a_{X,j}(0,k)\right)\langle u,w\rangle_V ,
$$
then the Haar pairing is invariant between the two actions. In the
adjoint decompositions below the divergence on the right is
$\operatorname{tr}(\operatorname{ad}_{\mathfrak p}Y)$, where $Y$ is the
parabolic component of the adjoint translate of $X$.

**Proof.** The common derivative terms give the derivative of
$k\mapsto\langle v(k),w(k)\rangle_V$ by the product rule. The two
coefficient terms give the divergence times this function by hypothesis.
The integration by parts in the preceding proof therefore applies to the
pair of actions. The computation of the divergence in the adjoint
decomposition depends only on the tangent projections and the adjoint
action. $\square$

**Proposition.** Suppose the Cartan decomposition of the inducing
homomorphism has discrete factor $M$ and a smooth logarithm $\log_A$
on the split factor. Let $\Phi^+$ be the set of positive real roots in
the normalized inducing character and put
$\rho=\tfrac12\sum_{\alpha\in\Phi^+}\alpha$. Write $D_\eta(Y)$ for the
differential of the normalized inducing action at the parameter $\eta$,
evaluated at a tangent vector $Y$ at the identity. For every
sesquilinear form $b$ on the inducing space, conjugate-linear in its
first variable, one has
$$
 b(D_\nu(Y)v,w)+b(v,D_{-\overline{\nu}}(Y)w)
 =2\rho(d\log_A(Y))b(v,w).
$$

**Proof.** The differential of the discrete factor vanishes, so
$D_\eta(Y)$ acts by the scalar $(\eta+\rho)(d\log_A(Y))$. Conjugating
the scalar in the first variable and adding the scalar in the second
gives $2\rho(d\log_A(Y))$. $\square$


**Proposition.** Let $\mathfrak g$ be a split semisimple real Lie algebra
with split Cartan subalgebra $\mathfrak a$. Let $j\colon B\to G$ be a
smooth homomorphism with injective differential. Suppose the image of
$dj$ is the sum of $\mathfrak a$ and the root spaces for a finite set
$S$ of roots. Let $c\colon\mathfrak a\to A$ be a real linear
isomorphism and let $\log_A\colon B\to A$ be a smooth additive
character. Suppose $d\log_A(Y)=c(dj(Y))$ whenever $dj(Y)$ belongs to
$\mathfrak a$, and suppose $G$ has a smooth linear representation
with injective differential. Then
$$
 \operatorname{tr}\!\left(\operatorname{ad}_{\operatorname{Lie}(B)}Y\right)
   =\sum_{\alpha\in S}\alpha(c^{-1}d\log_A(Y))
 \qquad(Y\in\operatorname{Lie}(B)).
$$
In particular, for normalized induction with these root functionals,
the coefficient contribution at $\nu$ and $-\overline{\nu}$ is the
adjoint trace times the coefficient pairing.

**Proof.** For $dj(Y)\in\mathfrak a$ the adjoint action on the Cartan
has eigenvalue zero, and the eigenvalue on each one-dimensional root
space is $\alpha(dj(Y))$. This proves the formula on the inverse image
of the Cartan. The logarithmic differential annihilates brackets, as
does the adjoint trace. Every vector in a root space in the image is
a bracket with a Cartan element on which that root takes the value one.
The image hypothesis and injectivity of $dj$ extend the identity to
every $Y$. The coefficient identity follows from the preceding
proposition. $\square$


**Proposition.** Let $B$ and $L$ be Lie subgroups of a real Lie group
$G$. Let $\pi\colon G\to G_0$ be a smooth homomorphism with injective
differential, where $G_0$ has split semisimple Lie algebra. Suppose the
differential images of $B$ and $L$ under $\pi$ are the given split Borel
and the imaginary-parameter centralizer, respectively. Suppose the
original logarithm on $B$ has the prescribed full Cartan differential.
Then its restriction to $B\cap L$ gives the adjoint trace on
$\operatorname{Lie}(B\cap L)$ after evaluation against the sum of the
positive roots of the Levi, expressed in the original Cartan coordinates.
Here $B\cap L$ has an inherited Lie structure with smooth inclusion,
and $G_0$ has a smooth linear representation with injective differential.

**Proof.** The differential image of $B\cap L$ is the intersection of
the two differential images. Since $d\pi$ is injective, it preserves
this intersection. The Borel intersection formula retains the full
Cartan and exactly the positive root spaces of the Levi. The chain
rule gives the original Cartan differential for the restricted
logarithm. The logarithmic root-sum identity therefore applies on
$B\cap L$. $\square$

**Proposition.** Let $\theta$ be a Cartan involution of a split semisimple
real Lie algebra $\mathfrak g$, acting by $-1$ on its split Cartan
$\mathfrak a$. Let $H\in\mathfrak a$ and let $\mathfrak l$ be its Lie
centralizer. Then the adjoint operators of $\mathfrak l$ have trace
zero. Every Lie subalgebra of $\mathfrak l$ fixed pointwise by $\theta$
admits a positive definite invariant symmetric form.

**Proof.** Since $\theta H=-H$, the centralizer is $\theta$-stable.
The ambient Killing form $\kappa$ restricts nondegenerately to
$\mathfrak l$, since $-\kappa(X,\theta X)>0$ for every nonzero
$X\in\mathfrak l$. Each adjoint operator of $\mathfrak l$ is skew for
this restriction and therefore has trace zero. On the fixed
subalgebra the negative of the restriction of $\kappa$ is positive
definite and invariant. $\square$


For a Lie subgroup $L\subseteq G$ whose projected differential has
image the imaginary-parameter centralizer, injectivity identifies
$\operatorname{Lie}(L)$ with this centralizer. Conjugating its
adjoint operators by the Lie equivalence preserves trace. The
differential of a compact subgroup of $L$ whose projected tangent
image lies in the fixed algebra of $\theta$ pulls back the positive
invariant form above.

**Proposition.** In the mixed Haar comparison, suppose the compact
and inducing subgroup differentials are injective and span the
ambient tangent Lie algebra. Suppose the ambient adjoint trace is
zero and the compact Lie algebra has a positive definite invariant
symmetric form. Then the orthogonal complement of the tangent
intersection gives the compatible projections for both actions.
If the two actions are compact covariant, give the prescribed compact
differential, and have the prescribed inducing evaluations at the
identity, the mixed trace identity gives invariance of the Haar
pairing.

**Proof.** Skewness for the positive invariant form gives vanishing
of the compact adjoint trace. The orthogonal splitting proposition
gives the common projections. For each compact element $k$, covariance
expresses evaluation at $k$ as evaluation at the identity of the action
of the adjoint translate of the tangent vector. Its inducing and
compact projections give the two terms in the pointwise formula.
The mixed adjoint-split Haar identity applies. $\square$


**Proposition.** Let $I(\nu)$ and $I(-\overline{\nu})$ be the normalized
principal series defined by the same discrete Cartan representation
and split Cartan logarithm. Suppose smooth Borel and compact product
factors give the compact realization, the logarithm vanishes on the
compact intersection, and the inducing representation on that
intersection is the restriction of the prescribed compact representation.
Assume the tangent sum and invariant-form hypotheses of the preceding
proposition, and assume the logarithmic root sum equals the adjoint
trace on the Borel. Then the pairing
$$
 (f,g)\longmapsto\int_K b(f(k),g(k))\,d\mu(k)
 \qquad(f\in I(\nu),\ g\in I(-\overline{\nu}))
$$
is invariant for the compact group and for the real Lie algebra.

**Proof.** Compact restriction identifies the two spaces with the same
smooth locally finite space of equivariant functions on $K$. Transport
the differentiated actions through these equivalences. Their compact
covariance and compact differentials follow from those of the
differentiated principal series. On a Borel direction, evaluation at the
identity gives the normalized inducing differential. The preceding
mixed trace identity gives the required coefficient contribution.
The mixed Haar comparison applies, and pullback through the two
compact restriction equivalences gives the displayed pairing. $\square$

**Proposition.** Let $G$ be a second-countable real Lie group with
smooth product factors in a Borel subgroup $B$ and a compact subgroup
$K$. Let $B\subseteq P\subseteq G$ and let $L$ be a closed Lie subgroup
of $P$ containing $P\cap K$. Suppose the inclusions of $B\cap L$ and
$K\cap L$ into $G$ are smooth immersions. Suppose a smooth
homomorphism $\pi$ from $G$ to a real Lie group $F$ with nondegenerate
Killing form identifies the projected Lie algebras of $B$ and $L$
with the split Cartan plus the positive root spaces and the
[[node:unitary_shimura.imaginary_levi_cartan|imaginary-parameter centralizer]]
for $\nu$, respectively. Assume that $d\pi$ is injective and that $F$
has a smooth homomorphism into the units of a real Banach algebra
with injective differential. Assume that the Cartan involution on
$\operatorname{Lie}(F)$ negates the split Cartan and fixes the projected
compact Lie algebra. Let the split Cartan logarithm be smooth with its
prescribed differential on the Cartan, and let the discrete Cartan
map be continuous. Suppose the logarithm vanishes on $B\cap K$ and
the discrete Cartan representation on $B\cap K$ agrees with the
restriction of a representation of $K$.
Normalize induction in $L$ by the positive roots whose coroots have
real $\nu$-value. For every Hermitian form $b$ on the finite-dimensional
complex coefficient space, the compact Haar integral
$$
 (f,g)\longmapsto \int_{K\cap L} b(f(k),g(k))\,d\mu(k)
$$
pairs the normalized principal series of $L$ at $\nu$ and
$-\overline{\nu}$ invariantly under $K\cap L$ and $\operatorname{Lie}(L)$.
Here the discrete Cartan map and the logarithm are the restrictions
of those on $B$. Compact restriction identifies both principal
series with the same smooth locally finite space of equivariant
functions on $K\cap L$. For the two Lie algebra actions transported
to this space, the integral of $b$ satisfies the same mixed
infinitesimal identity.

**Proof.** Identify the intersections with the inverse images of $B$
and $K$ under the inclusion of $L$ and transport their Lie structures.
The compact intersection is closed in $K$. The smooth factors of
every $l\in L$ belong to $B\cap L$ and $K\cap L$, since the compact
factor lies in $P\cap K$. Their restrictions are smooth by the
immersion hypotheses. The differentiated product identity gives
the tangent sum in $L$. Transporting the restricted logarithmic
trace identity gives the adjoint trace of the Borel of $L$.
The Killing form gives trace zero on $\operatorname{Lie}(L)$ and
an invariant positive definite form on $\operatorname{Lie}(K\cap L)$.
The compact inducing compatibility restricts from $B\cap K$.
Apply the preceding mixed Haar comparison to $L$. The compact
restriction equivalences intertwine the transported Lie algebra
actions and identify the integrands pointwise, which gives the
infinitesimal identity on the common space. $\square$

**Corollary.** Under the subgroup hypotheses of the preceding
proposition, assume that the compact representation $\kappa$ of $K$
restricts irreducibly to $B\cap K$ and smoothly to $K\cap L$. Then
$\kappa|_{K\cap L}$ has multiplicity one in the common compact
realization of the Levi principal series.

**Proof.** The inclusions $B\subseteq P$ and $P\cap K\subseteq L$
give $B\cap K\subseteq L$. Thus the compact inducing subgroup in
the Levi is identified with $B\cap K$ by inclusion. Compact
Frobenius reciprocity identifies the multiplicity space with the
endomorphisms of $\kappa|_{B\cap K}$, which have complex dimension
one by Schur's lemma. $\square$

**Proposition.** Let $K$ be a compact Lie group with finite right
Haar measure $\mu$. Let $C$ be a group with a homomorphism to $K$, and
let $T$ be the smooth locally finite part of the coinduction to $K$
of a complex $C$-representation $V$. For a Hermitian form $h$ on $V$,
the formula
$$
H(v,w)=\int_K h(v(k),w(k))\,d\mu(k)
$$
defines a $K$-invariant Hermitian form on $T$. Suppose that $\mu$ is
also left invariant and that the pointwise formula of the preceding
proposition holds with $c_j(s)=\exp(sZ_j)$ for $Z_j\in\operatorname{Lie}(K)$.
Here $\partial_jv(0,k)$ is the evaluation at the identity of
$d\pi(Z_j)\pi(k)v$, where $\pi$ is the right translation action on $T$.
If the inducing term satisfies the divergence identity of the preceding
proposition with $h$ in place of $\langle\, ,\,\rangle_V$, then
$H(A(X)v,w)+H(v,A(X)w)=0$ for every $X$ and $v,w\in T$.

**Proof.** Evaluation at the identity pulls $h$ back to a sesquilinear
form on $T$. The sesquilinear orbit calculation proves continuity of its
evaluation along pairs of translates, so the defining integrals exist.
Linearity of integration and commutation with complex conjugation give
sesquilinearity and Hermitian symmetry. Right invariance of $\mu$
gives $K$-invariance. The same orbit calculation gives the product
rule for $f(k)=h(v(k),w(k))$ along the exponential curves. The
divergence identity and Haar integration by parts then give the
infinitesimal invariance equation. $\square$

**Corollary.** Suppose the compact and parabolic tangent
decompositions satisfy the hypotheses of the trace proposition.
Let $r_P$ denote the projection onto $\mathfrak p$, and assume
that the pointwise action of $X$ is the inducing term evaluated
on $r_P\operatorname{Ad}(u(k))X$ plus the compact orbit differential
on $r_W\operatorname{Ad}(u(k))X$. Use the actual exponential
curves of the compact group, and assume the ambient group has
the smooth realization with injective differential used for
the adjoint derivative. If the sum of the two inducing pairings
at $Y\in\mathfrak p$ is
$\operatorname{tr}_{\mathfrak p}\operatorname{ad}_{\mathfrak p}(Y)$
times the inducing Hermitian form, then the compact Haar pairing
is both compact invariant and infinitesimally invariant.

**Proof.** Choose a basis of $W$ and take its exponential curves
in $K$. The coordinates of $r_W\operatorname{Ad}(u(k))X$ are the
real coefficients in the compact term of the pointwise formula.
Their derivatives are the coordinates of the brackets with the
corresponding compact generators. The trace proposition identifies
their sum with the adjoint trace of
$r_P\operatorname{Ad}(u(k))X$ on $\mathfrak p$. The compact orbit
derivative supplies the derivatives of the inducing functions.
The preceding proposition therefore applies. $\square$

**Corollary.** Let $G$ have semisimple Lie algebra $\mathfrak g$,
and let $P$ and $K$ be a parabolic subgroup and a compact subgroup
with smooth inclusions. Suppose that their differential images
span $\mathfrak g$ and that the compact image is fixed by a Cartan
involution. Assume the ambient smooth realization with injective
differential used above. Suppose that the half-modular differential
on $P$ satisfies the adjoint trace identity. For a smooth Levi
retraction $p\colon P\to L$, consider the normalized action of
$\mathfrak g$ on the compact realization, with compact covariance,
the compact differential, and the prescribed parabolic evaluation
at the identity. If the real Levi action preserves a Hermitian
form $h$ on the coefficient, the Haar integral of $h$ is invariant
under the compact action and the real ambient Lie algebra. If $h$
is positive definite and the Haar measure is positive on nonempty
open sets, the normalized compact action is unitarizable.

**Proof.** Use the compact orthogonal complement constructed
above. At each point of $K$, covariance reduces evaluation of an
ambient tangent vector to evaluation at the identity of its
adjoint translate. The compact and parabolic evaluation identities
give the two terms of the pointwise formula. The Levi contribution
to the sum of the infinitesimal pairings vanishes. The scalar
contribution is twice the real part of the half-modular
differential, which is the parabolic adjoint trace by hypothesis.
The preceding corollary proves invariance of the Haar pairing.
Positive definiteness follows from the first proposition when $h$
is positive definite. For the action constructed from the original
subgroup inclusions, the compact and parabolic identities are
those of the
[[node:unitary_shimura.normalized_parabolic_inducing_action|normalized Levi action]].
The second-countable compact group has the required left and right
invariant Haar measure. $\square$

Under these hypotheses, the normalized action constructed from the
original subgroup inclusions therefore preserves the Haar integral
of every invariant Hermitian form on the Levi module. The identity
for the integral uses the canonical Haar measure of $K$.

## Finite-dimensional compact subrepresentations

**Proposition.** Let $K$ be a compact real Lie group with a finite
right-invariant Borel measure positive on every nonempty open set.
Every smooth finite-dimensional complex representation $\rho$ of
$K$ admits a $K$-invariant positive definite Hermitian form.

**Proof.** Let $j$ identify the representation space linearly with a
finite-dimensional complex inner product space. The orbit map
$v\mapsto (k\mapsto j(\rho(k)v))$ intertwines $\rho$ with right
translation on coinduction from the trivial group. Its image is
smooth and finite dimensional, and evaluation at the identity proves
injectivity. Pull back the positive definite Haar form. $\square$

**Proposition.** Let $\rho$ be a representation of a group on a
finite-dimensional complex inner product space, preserving its inner
product. If a $\rho$-invariant Hermitian form $h$ has a negative
diagonal value, there is a nonzero invariant subspace on which $h$
is negative definite.

**Proof.** Write $h(v,w)=\langle Av,w\rangle$ by Riesz representation.
Hermitian symmetry makes $A$ self-adjoint. Invariance of both forms
implies $A\rho(k)=\rho(k)A$ for every $k$. The diagonal value of
$h$ in an orthonormal eigenbasis of $A$ is a sum of eigenvalues
times squared moduli of coordinates. A negative value forces a
negative eigenvalue. Its eigenspace is invariant and $h$ restricts
to that eigenvalue times the positive definite inner product. $\square$

**Proposition.** For a real Lie group $K$, realize the right
translation action on scalar functions as coinduction from the
trivial subgroup. Its smooth locally finite part contains every
matrix coefficient of a smooth finite-dimensional representation.
It is closed under pointwise products and nonnegative integral powers.

**Proof.** For a linear functional $\ell$ on the representation,
the map $v\mapsto(k\mapsto\ell(\rho(k)v))$ intertwines the
representation with right translation. Its image is smooth and
finite dimensional. Given two smooth locally finite functions,
take finite-dimensional smooth invariant subspaces containing them.
Pointwise multiplication intertwines the diagonal action on the
tensor product with right translation. The image is again smooth
and finite dimensional. The constant functions are invariant,
which gives the assertion for all powers. $\square$

**Proposition.** Let $i\colon C\to K$ be a continuous homomorphism
from a compact group to a real Lie group. Let $q\colon K\to\mathbb R$
be continuous, nonnegative, and smooth locally finite for right
translation. Suppose $q(1)=1$ and $q(i(c))<1$ for every $c\ne1$.
For every nonzero finite-dimensional continuous complex
representation $\rho$ of $C$, the smooth locally finite part of
coinduction along $i$ has a function with nonzero value at $1$.

**Proof.** Equip the coefficient space with a positive definite
Hermitian form, and choose $v\ne0$. Use the scalar estimate with
weight $c\mapsto q(i(c^{-1}))$ and function
$c\mapsto\operatorname{Re}\langle v,\rho(c)v\rangle$.
It gives a positive weighted integral for some $n\ge0$.
Choose a smooth finite-dimensional right translation subspace
containing $q^n$. On it average the maps
$s\mapsto s(i(c^{-1}))\rho(c)v$ with respect to left Haar measure.
Left invariance makes the average a $C$-intertwiner. By compact
Frobenius reciprocity, its value at $q^n$ is the value at $1$ of a
smooth locally finite coinduced function. Pairing that value with
$v$ gives the positive weighted integral, so it is nonzero. $\square$

**Proposition.** Every nonzero faithful smooth finite-dimensional
unitary representation $\rho$ of a real Lie group $K$ provides a
function $q$ as in the preceding proposition whenever $i$ is
injective.

**Proof.** Write $d=\dim\rho$ and
$q(k)=\tfrac12+\tfrac{1}{2d}\operatorname{Re}\operatorname{tr}\rho(k)$.
Each diagonal entry in an orthonormal basis has real part in
$[-1,1]$, so $q\ge0$ and $q(1)=1$. If $k\ne1$, faithfulness
implies that $\rho(k)$ moves some basis vector. The real part of
that diagonal coefficient is strictly less than $1$, by the norm
of the difference between the vector and its translate. Hence
$q(k)<1$. In a unitary representation, the conjugate of a diagonal
coefficient is the corresponding diagonal coefficient of the
dual representation. The dual is smooth because its coordinate
functions are evaluations of the original orbits at $k^{-1}$.
Thus $q$ is a linear combination of smooth finite-dimensional
matrix coefficients. $\square$

For compact $K$, the preceding positive definite form construction
makes any nonzero faithful smooth finite-dimensional representation
unitary for a suitable invariant inner product. The same scalar
function therefore exists from a faithful smooth representation.

**Lemma.** Let $p\colon\widetilde K\to K$ be a central double cover.
Let $\rho$ be a faithful representation of $K$ and let $\tau$ be a
nonzero genuine complex representation of $\widetilde K$. Then
$(\rho\circ p)\oplus\tau$ is faithful. The direct sum is smooth
when both summands are smooth and finite dimensional.

**Proof.** An element in the kernel of the sum belongs to $\ker p$
by faithfulness of $\rho$. Its only possibilities are $1$ and the
nontrivial covering involution. Genuineness makes that involution
act by $-1$ on the nonzero space of $\tau$, so the kernel is trivial.
The finite-dimensional orbit maps of the sum are the pairs of the
orbit maps of the two summands. $\square$

**Proposition.** Under the scalar function hypothesis of the
coinduction proposition, let $V$ be a smooth locally finite
$C$-representation with a $C$-invariant Hermitian form $h$.
For each sign that occurs among the diagonal values of $h$,
the same sign occurs among the diagonals of its Haar integral
on the smooth locally finite part of coinduction to $K$.

**Proof.** Suppose $h(v,v)<0$. Choose a smooth finite-dimensional
invariant subspace containing $v$. By the definite subspace
proposition, its restriction has a nonzero invariant subspace
$U$ on which $h$ is negative definite. Coinduction from $U$
has a smooth locally finite function with nonzero value at $1$.
Its image in coinduction from $V$ has values in $U$. Its diagonal
integrand is nonpositive everywhere and strictly negative at $1$.
Continuity and positivity of Haar measure on nonempty open sets
make its integral strictly negative. Applying this to $-h$ proves
the assertion for positive values. $\square$

**Proposition.** Let $V$ and $W$ be complex representations each
equipped with a group action and a real Lie algebra action. Suppose
both are jointly irreducible, meaning that the only complex subspaces
invariant under both actions are zero and the entire space. Suppose
the group action on $W$ is locally finite and there is a nonzero
intertwiner from a finite-dimensional group representation to $W$
whose intertwining space has dimension one. Let $h$ and $H$ be
invariant Hermitian forms on $V$ and $W$, respectively, with $h\ne0$.
Assume that if $h$ has a positive diagonal value, then $H$ has a
positive diagonal value, and that if $h$ has a negative diagonal
value, then $H$ has a negative diagonal value. If $W$ is
unitarizable, then $V$ is unitarizable.

**Proof.** If $H=0$, both sign implications force the diagonal
of $h$ to vanish identically. The Hermitian polarization identity
then gives $h=0$, a contradiction. By uniqueness of invariant
Hermitian forms for the specified compact multiplicity, $H$ is a
nonzero real multiple of an invariant positive definite form.
The sign implications make $h$ semidefinite with the sign of $H$.
The radical of $h$ is invariant under both actions and is proper
because $h\ne0$. It is zero by joint irreducibility. The
semidefinite radical criterion therefore gives a positive definite
invariant form, namely $h$ or $-h$. $\square$

**Corollary.** In the compact realization of normalized parabolic
induction, suppose the Haar integral of a nonzero invariant Levi
Hermitian form is invariant for the ambient action. Suppose the
compact inducing action is smooth locally finite and the scalar
function hypothesis holds. If the Levi and induced modules are
jointly irreducible, and the induced module has a compact type of
multiplicity one, unitarizability of the induced module implies
unitarizability of the Levi module.

**Proof.** Restrict the compact action on the Levi coefficient to
the compact inducing group. The preceding sign comparison supplies
the two sign implications for the Haar form. Apply the abstract
converse. $\square$
