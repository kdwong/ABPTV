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
- unitary_shimura.parabolic_compact_differential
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
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalNormalizedInducingDuality
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviBorelTrace
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviCompactMultiplicity
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactHaarTranslationDerivative
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteOrbitObservation
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteOrbitSesquilinear
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactPeakIntegral
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactFiniteInvariantInnerProduct
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactHermitianSignSubspaces
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactScalarMatrixCoefficients
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoinductionNonzero
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactFaithfulPeak
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.FaithfulCompactCoverRepresentation
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantHermitianSignReflection
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicComplementTrace
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCartanTraceComparison
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCartanRootTrace
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringParabolicNormalization
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactOrthogonalSplit
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactHaarMeasure
  declarations:
  - Langlands.RealCoveringGroups.exists_compactInductionHaarPairing
  - Langlands.RealCoveringGroups.exists_invariant_compactInductionHaarPairing_of_divergence
  - Langlands.RealCoveringGroups.normalizedInducingRepresentation_mfderiv_one_pair_negConj
  - Langlands.RealCoveringGroups.originalBorel_logarithmic_root_sum_eq_trace_ad
  - Langlands.RealCoveringGroups.originalLeviBorel_restricted_logarithmic_root_sum_eq_trace_ad
  - Langlands.RealCoveringGroups.originalBorel_normalizedInducing_pair_eq_trace_ad
  - Langlands.RealCoveringGroups.finrank_originalLevi_compactType_common_realization
  - Langlands.RealCoveringGroups.integral_leftTranslation_derivative_eq_zero
  - Langlands.RealCoveringGroups.integral_leftTranslation_product_derivative_eq_zero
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
  - Langlands.RealCoveringGroups.imaginaryLevi_adjoint_trace_and_compact_invariant_form
  - Langlands.RealCoveringGroups.originalLevi_adjoint_trace_and_compact_invariant_form
  - Langlands.RealCoveringGroups.isUnitarizable_of_invariantHermitianForm_of_detected_signs
  - Langlands.RealCoveringGroups.neg_trace_adjoint_parabolicComplement
  - Langlands.RealCoveringGroups.sum_parabolicComplement_bracket_coeff_eq_neg_trace
  - Langlands.RealCoveringGroups.realLieCharacter_eq_trace_ad_of_cartan_root_span
  - Langlands.RealCoveringGroups.trace_ad_eq_sum_of_lifted_eigenspaces
  - Langlands.RealCoveringGroups.trace_ad_eq_sum_selected_roots
  - Langlands.RealCoveringGroups.sum_roots_of_imaginary_parameter_zero
  - Langlands.RealCoveringGroups.two_re_halfModularCharacter_differential_eq_trace_ad_of_doubleCover
  - Langlands.RealCoveringGroups.two_re_halfModularCharacter_differential_eq_trace_ad_coverPreimage
  - Langlands.RealCoveringGroups.trace_eq_zero_of_bilinForm_skew
  - Langlands.RealCoveringGroups.exists_parabolicCompactSplittings_of_invariant_form
  - Langlands.RealCoveringGroups.exists_cartanFixed_invariant_form_and_adjoint_traces
  - Langlands.RealCoveringGroups.isMulRightInvariant_haar_of_compact
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 8, preservation of unitarizability in normalized parabolic induction
---

# The Haar Pairing in Compact Induction

**Supplementary results.** The additional analytic assertions on this page are used in independent comparisons of parabolic induction. Their original proofs are identified in the [reference edition](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/compact_induction_haar_pairing.md).

**Proposition (the compact pairing).** Let $K$ be a compact real Lie group with finite Haar
measure $\mu$ of full support, let $i:C\to K$ be a homomorphism, and let $\sigma$ be a complex
representation of $C$ on $V$. Let $T$ consist of the functions $v:K\to V$ satisfying
$v(i(c)k)=\sigma(c)v(k)$ and belonging to a finite-dimensional smooth subrepresentation for
right translation. For every sesquilinear form $h$ on $V$, conjugate-linear in its first
variable, the form
$$
H_h(v,w)=\int_K h(v(k),w(k))\,d\mu(k)
$$
is $K$-invariant. It is Hermitian when $h$ is Hermitian, and positive definite when $h$ is
positive definite.

**Proof.** The translates of $v$ and $w$ lie in a common finite-dimensional smooth space.
Evaluation at the identity maps this space into a finite-dimensional subspace of $V$, where $h$
is continuous. The integrand is therefore continuous. Right invariance follows by a change of
variables, since a compact group is unimodular. If $h$ is positive definite and $v\ne0$, the
diagonal integrand is positive on a nonempty open set. $\square$

**Lemma (Haar differentiation).** Let $c:\mathbb R\to K$ satisfy $c(0)=1$. For a continuous
scalar function $F$ suppose that $\partial_c F(t,k)=\frac d{dt}F(c(t)k)$ exists and is jointly
continuous. Then $\int_K\partial_c F(0,k)\,d\mu(k)=0$. For $c(t)=\exp(tZ)$, a smooth locally
finite action $\pi$ and $u_t=\pi(\exp(tZ)k)u$, one has $u_t'=d\pi(Z)u_t$. Thus linear
functionals commute with this derivative and sesquilinear forms satisfy the real product rule.

**Proof.** Left invariance makes the integral of $F(c(t)k)$ constant. Its derivative can be
taken under the integral since $\partial_c F$ is bounded on $[-1,1]\times K$. The one-parameter
group law gives the orbit derivative in a finite-dimensional smooth invariant subspace. The real
product rule there also gives joint continuity of the differentiated pairings. $\square$

**Proposition (mixed infinitesimal invariance).** Fix a real tangent vector $X$. Let
$A_1(X),A_2(X)$ act on $T$ with the pointwise formulas
$$
(A_m(X)v)(k)=D_m(k)v(k)+\sum_j a_j(k)\partial_j v(k),\qquad m=1,2.
$$
Here $\partial_j$ is differentiation at zero along $c_j(t)k$, with $c_j(0)=1$ and $j$ in a
finite set. The $D_m(k)$ are complex linear and the coefficients $a_j$ are real. Assume the
functions, coefficients and their derivatives along these curves are continuous, with the
derivatives jointly continuous in $(t,k)$ and the product rule valid for the coefficient
pairings. If for all $k,u,z$,
$$
h(D_1(k)u,z)+h(u,D_2(k)z)=\sum_j(\partial_j a_j)(k)\,h(u,z),
$$
then $H_h(A_1(X)v,w)+H_h(v,A_2(X)w)=0$.

**Proof.** With $F(k)=h(v(k),w(k))$, the sum of the two integrands is
$\sum_j\partial_j(a_jF)(k)$. Each summand integrates to zero by Haar differentiation. For the
exponential curves of a compact realization the orbit formula supplies the required product
rule. $\square$

**Lemma (the adjoint trace).** Let $\mathfrak p,\mathfrak k$ be Lie subalgebras of a
finite-dimensional real Lie algebra $\mathfrak g$. Suppose $\mathfrak g=\mathfrak p\oplus W$,
$\mathfrak k=N\oplus W$, and the two projections to $W$ agree on $\mathfrak k$. Denote by
$r_W,r_{\mathfrak p}$ the projections from $\mathfrak g$. Suppose that the adjoint operators of
$\mathfrak g$ and $\mathfrak k$ have trace zero and $[W,N]\subseteq W$. For any basis $(e_j)$ of
$W$ with dual basis $(e_j^*)$,
$$
\sum_j e_j^*(r_W[e_j,X])
=-\operatorname{tr}_W(r_W\operatorname{ad}(X)|_W)
=\operatorname{tr}_{\mathfrak p}\operatorname{ad}_{\mathfrak p}(r_{\mathfrak p}X).
$$
Such decompositions exist when $\mathfrak g=\mathfrak p+\mathfrak k$ and $\mathfrak k$ carries a
positive invariant inner product. Take $N=\mathfrak p\cap\mathfrak k$ and $W=N^\perp$ in
$\mathfrak k$.

**Proof.** The first equality sums the diagonal entries. Write $X=Y+Z$ according to $\mathfrak
g=\mathfrak p\oplus W$. On $\mathfrak g$, the $\mathfrak p$ block of $\operatorname{ad}(Y)$ is
$\operatorname{ad}_{\mathfrak p}(Y)$, so its trace is the negative of the trace on the $W$
block. On $\mathfrak k$, the $N$ block of $\operatorname{ad}(Z)$ vanishes, so its $W$ block has
trace zero. For the orthogonal choice, invariance gives $[N,N^\perp]\subseteq N^\perp$. The two
projections then coincide on $\mathfrak k$. $\square$

Let $u:K\to G$ be the compact homomorphism and identify $\mathfrak k$ with its differential
image. Put $x_k=\operatorname{Ad}(u(k))X$ and $a_j(k)=e_j^*(r_W x_k)$. Along $\exp(te_j)k$ the
[[node:unitary_shimura.compact_adjoint_variation|adjoint derivative]] of $x_k$ is $[e_j,x_k]$. The preceding lemma thus identifies the divergence
$\sum_j\partial_j a_j$ with the adjoint trace at $r_{\mathfrak p}x_k$. Compact covariance, the
compact differential and the inducing evaluation at the identity give the pointwise formulas of
the mixed proposition. [[node:unitary_shimura.parabolic_compact_differential|Differentiation in the compact realization]].

**Lemma (the normalizing character).** Let $\mathfrak p$ be identified, by an injective
differential $j$, with $\mathfrak a\oplus\bigoplus_{\alpha\in S}\mathfrak g_\alpha$ in a split
real semisimple Lie algebra. For $jY\in\mathfrak a$ one has
$$
\operatorname{tr}_{\mathfrak p}\operatorname{ad}_{\mathfrak p}(Y)=\sum_{\alpha\in S}\alpha(jY).
$$
If $\lambda:\mathfrak p\to\mathbb R$ kills brackets and agrees with this trace on
$j^{-1}\mathfrak a$, it agrees on all of $\mathfrak p$. For a smooth complex character $\chi$ of
$P$ and $Y\in\mathfrak p$,
$$
2\operatorname{Re}d\chi(Y)=\log|\chi(\exp Y)|^2.
$$

**Proof.** On the Cartan subalgebra the eigenvalue is zero and each split root space is
one-dimensional. More generally an eigenspace of weight $b$ contributes $b$ times its dimension.
Both trace and $\lambda$ vanish on brackets. Every root vector $v$ is $[H,v]/\alpha(H)$ for some
$H\in\mathfrak a$ with $\alpha(H)\ne0$. This proves equality on a spanning set. The character
formula follows from $\chi(\exp Y)=\exp(d\chi(Y))$. In particular $\log|\det(\exp
D)|=\operatorname{Re}\operatorname{tr}D$. $\square$

**Corollary (normalized induction).** For the [[node:unitary_shimura.cocharacter_conjugation|split extension]] of the imaginary-parameter
Levi, assume that the radical tangent algebra consists of the root spaces with
$\operatorname{Im}\nu(\alpha^\vee)>0$, and that the Levi is the [[node:unitary_shimura.imaginary_levi_cartan|centralizer of the imaginary parameter]]. Let
$\chi_P$ be the positive half-modular character, whose squared modulus on Cartan exponentials is
the absolute determinant of the Levi action on the radical. Then
$2\operatorname{Re}d\chi_P(Y)=\operatorname{tr}_{\mathfrak p}\operatorname{ad}_{\mathfrak p}(Y)$
for every $Y$. The equality pulls back to a [[node:unitary_shimura.central_double_cover_definition|central double cover]] which is a local diffeomorphism
of second-countable real Lie groups.

For a smooth retraction $p:P\to L$ and a real Levi action $d\sigma$ preserving a Hermitian form
$h$, the [[node:unitary_shimura.normalized_parabolic_inducing_action|normalized inducing operator]] is $d\sigma(dp(Y))+d\chi_P(Y)\operatorname{id}$. Under the
adjoint-trace and compact-realization hypotheses above, $H_h$ is invariant for the real Lie
algebra and $K$. Positive definite $h$ gives a unitarizable module.

**Proof.** On a Cartan direction the logarithm of the radical determinant is the sum of the
positive-imaginary roots. The Levi roots occur in opposite pairs, so the root sum of the whole
parabolic has the same value. Apply the normalizing-character lemma. On a cover the half-modular
character pulls back and the isomorphism of Lie algebras conjugates the two adjoint operators.
In the sum of the inducing pairings the two Levi terms cancel, leaving
$2\operatorname{Re}d\chi_P(Y)h$. At $Y=r_{\mathfrak p}x_k$ this is the divergence in the mixed
proposition. The compact pairing proposition gives the remaining conclusions. $\square$

**Corollary (the mixed parameters).** Let $B$ be a split Borel with a smooth logarithm
$\ell:B\to A$ into a real vector space. Suppose its differential on the split Cartan is the
prescribed coordinate isomorphism $c:\mathfrak a\to A$ under the injective Lie inclusion, and
use a continuous discrete Cartan factor. Write $2\rho=\sum_{\alpha>0}\alpha\circ c^{-1}$.
Suppose smooth Borel and compact factors give the common compact realization for $I(\nu)$ and
$I(-\overline\nu)$, $\ell$ vanishes on the compact intersection, and its inducing representation
agrees there with the prescribed compact action. Under the tangent spanning and invariant-form
hypotheses of the adjoint-trace lemma and the adjoint derivative above, $H_h$ pairs the two
principal series invariantly for every Hermitian coefficient form $h$.

The same assertion holds inside the imaginary-parameter Levi, with $B,K$ replaced by $B\cap
L,K\cap L$, whenever the two immersions and smooth product factors give the inherited compact
realization, the projected Lie algebras are the indicated Borel and centralizer, and the
[[node:unitary_shimura.cartan_involutions|Cartan involution]] negates the split Cartan and fixes the projected compact algebra. The
positive root sum is then restricted to Levi roots. If $B\subseteq P$, $P\cap K\subseteq L$, and
the prescribed smooth finite-dimensional $K$-representation restricts irreducibly to $B\cap K$,
its restriction to $K\cap L$ has multiplicity one.

**Proof.** The discrete differential vanishes. The two inducing scalars therefore sum, after
conjugation in the first variable, to $2\rho(d\ell(Y))$. This is the Borel adjoint trace on
Cartan directions, hence everywhere by the normalizing-character lemma. Apply mixed
infinitesimal invariance on the common space. In the Levi the tangent intersection retains the
Cartan and precisely the positive Levi root spaces. The centralizer is stable under the Cartan
involution. The restriction of the ambient Killing form to the centralizer is nondegenerate
because $-\kappa(X,\theta X)>0$ for $X\ne0$, and gives a positive invariant form after negation
on the compact subalgebra. The adjoint operators have trace zero since each is conjugate to its
negative transpose. Thus the same argument applies. Finally $B\cap K\subseteq P\cap K\subseteq
L$ identifies the compact inducing subgroup in the Levi with $B\cap K$. Compact Frobenius
reciprocity identifies the multiplicity space with the endomorphisms of the irreducible
restriction, which have dimension one. $\square$

## Finite-dimensional compact subrepresentations

**Lemma (detection at the identity).** Let $C$ be compact and let $i:C\to K$ be a continuous
homomorphism into a real Lie group. Assume there is a continuous function $q:K\to\mathbb
R_{\ge0}$ that is smooth and locally finite for right translation, with $q(1)=1$ and $q(i(c))<1$
for every $c\ne1$. For each nonzero finite-dimensional continuous complex representation
$\sigma$ of $C$, there is a smooth locally finite coinduced function whose value at $1$ is
nonzero.

**Proof.** Choose a positive inner product on the coefficient space and $v\ne0$. Put
$w(c)=q(i(c^{-1}))$ and $f(c)=\operatorname{Re}\langle v,\sigma(c)v\rangle$. For Haar measure on
$C$, one has $\int_C w^n f>0$ for some $n$. Indeed, set $\delta=f(1)/2$ and choose $a<b<1$ with
$0\le a$ an upper bound for $w$ on $\{f\le\delta\}$. The open set $U=\{w>b,\ f>\delta\}$
contains $1$. The integral is at least $\delta b^n\mu(U)-\|f\|_\infty a^n\mu(C)$, which is
positive for large $n$. The same estimate holds on every compact measured space with full
support and a continuous real function positive at the specified point and a continuous
nonnegative weight with strict maximum $1$ there.

Products of smooth locally finite scalar functions are smooth and locally finite, since
multiplication is equivariant on the tensor product of their finite-dimensional translation
spaces. The function
$$
g(k)=\int_C q(i(c^{-1})k)^n\sigma(c)v\,d\mu(c)
$$
satisfies $g(i(d)k)=\sigma(d)g(k)$ by left invariance. Its right translates lie in a
finite-dimensional smooth space, as the displayed construction intertwines right translation on
a finite-dimensional space containing $q^n$. Its value at $1$ has positive real pairing with
$v$. $\square$

A nonzero faithful smooth finite-dimensional unitary representation $\rho$ of $K$ supplies such
a function for injective $i$. For $d=\dim\rho$ take
$q(k)=(1+\operatorname{Re}\operatorname{tr}\rho(k)/d)/2$. Unitarity gives $0\le q\le1$, with
equality at the upper bound only when $\rho(k)=1$. Matrix coefficients and their conjugates are
smooth and locally finite by equivariance. If $K$ is compact, averaging any positive inner
product first makes a faithful smooth representation unitary. For a central double cover
$p:\widetilde K\to K$ and a nonzero genuine representation $\tau$, the sum $(\rho\circ
p)\oplus\tau$ is faithful whenever $\rho$ is faithful. Indeed $\rho\circ p$ detects points
outside the kernel and the nontrivial element of the kernel acts as $-1$ on $\tau$.

**Proposition (signs under compact induction).** In the compact setting of the first
proposition, assume the preceding detection hypothesis for $i:C\to K$ with $C$ compact. For
every invariant Hermitian form $h$ on a smooth locally finite $C$-module, each sign occurring on
the diagonal of $h$ occurs on the diagonal of $H_h$.

**Proof.** For a negative vector, take a finite-dimensional invariant subspace containing it and
average a positive inner product over $C$. Relative to this inner product $h$ is represented by
a self-adjoint equivariant operator. A negative eigenspace $U$ is nonzero, invariant, and
negative definite for $h$. Detection supplies a coinduced function with values in $U$ nonzero at
$1$. Its diagonal is nonpositive everywhere and strictly negative on an open set, so its
integral is negative. Apply the same argument to $-h$ for the positive sign. $\square$

**Corollary (the converse for irreducible modules).** Suppose $V,W$ are jointly irreducible for
their group and real Lie algebra actions, and $W$ has locally finite compact action and there
exists a finite-dimensional $K$-representation $E$ with $\dim_{\mathbb
C}\operatorname{Hom}_K(E,W)=1$. Let $h\ne0$ and $H$ be invariant Hermitian forms on $V,W$. If
every sign attained by $h$ is attained by $H$ and $W$ is unitarizable, then $V$ is unitarizable.
This applies to normalized compact induction when $H=H_h$ under the hypotheses of the preceding
results.

**Proof.** Polarization gives a nonzero diagonal value of $h$, hence of $H$. The
[[node:unitary_shimura.hermitian_quotient|uniqueness theorem for invariant Hermitian forms]] with the specified compact multiplicity makes $H$ a nonzero real multiple of
a positive invariant form. The sign condition makes $h$ semidefinite. Its radical is a proper
joint invariant subspace and is zero by irreducibility. One of $h,-h$ is therefore a positive
definite invariant form. $\square$
