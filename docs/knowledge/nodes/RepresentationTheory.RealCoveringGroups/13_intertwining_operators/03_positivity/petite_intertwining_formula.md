---
id: unitary_shimura.petite_intertwining_formula
title: Intertwining operators on petite multiplicity spaces
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.petite_simple_intertwiner
- unitary_shimura.compact_multiplicity_weyl_action
- unitary_shimura.rank_one_weyl_operator
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.IntertwinerWordOperators
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteIntertwinerProducts
  declarations:
  - Langlands.RealCoveringGroups.intertwinerWordOperator
  - Langlands.RealCoveringGroups.intertwinerWordOperator_eq_weylWordOperator
  - Langlands.RealCoveringGroups.weylWordRegular_smul_eventually
  - Langlands.RealCoveringGroups.weylWordOperator_eventuallyEq_of_regular
  - Langlands.RealCoveringGroups.weylWordOperator_eq_of_continuous_representatives
  - Langlands.RealCoveringGroups.weylWordOperator_smul_meromorphic
  - Langlands.RealCoveringGroups.intertwiner_smul_meromorphic_of_regular
  - Langlands.RealCoveringGroups.compact_petite_intertwiner_product
  - Langlands.RealCoveringGroups.linear_petite_intertwiner_product
  - Langlands.RealCoveringGroups.original_petite_intertwiner_product
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Corollary 13.19 and equations (13.20), p. 741; factorization (13.12), p. 739
generality:
  reviewed: true
  prompt: Are both original cases included, and is the analytic factorization assumption explicit?
  verdict: Both cases retain the original compact multiplicity and Weyl action. Proposition 13.18 proves every simple factor. Equation (13.12) is an accepted analytic hypothesis, not a Lean theorem. Ordinary values are values of continuous holomorphic representatives; no singular value is assigned by field inversion at zero.
tags:
- unitary-shimura
- abptv
---

# Intertwining operators on petite multiplicity spaces

**Accepted analytic hypothesis.** The standard-intertwiner factorization
theorem, ABPTV (13.12), is assumed without a Lean proof. The owner explicitly
authorized this assumption on 20 November 2026. For every pseudospherical
inducing representation \(\delta\), every complex parameter \(\nu\), and
\(u,v\in W\) satisfying \(\ell(uv)=\ell(u)+\ell(v)\), it asserts
\[
T(uv,\delta,\nu)=T(u,v\delta,v\nu)\circ T(v,\delta,\nu)
\]
as meromorphic operators on the original normalized principal series.
Every operator is normalized to be the identity on the distinguished
compact type \(\mu_0\). The induced factorization on compact multiplicities
uses the identifications supplied by this same extension \(\mu_0\).
This assertion is retained as the explicit hypothesis `hfactor`.

Let \(M\) be the compact Cartan subgroup, let \(\delta\) be pseudospherical,
and let \(\mu\) be petite. Use the original
[[node:unitary_shimura.compact_multiplicity_weyl_action|compact multiplicity space and Weyl action]]
\[
\mathcal H_\mu=\operatorname{Hom}_M(V_\mu,V_{\mu_0}),\qquad
\sigma_\mu:W\longrightarrow\operatorname{GL}(\mathcal H_\mu).
\]
Fix a reduced expression
\[
w=s_{\alpha_r}\cdots s_{\alpha_1},\qquad
w^{(j)}=s_{\alpha_j}\cdots s_{\alpha_1},\quad w^{(0)}=1.
\]
Put \(\tau_\alpha=1\) in the linear case. In the genuine double-cover case
put \(\tau_\alpha=2\) for a metaplectic root and one otherwise, where
metaplecticity is the original smooth nonfactorization condition of
[[result:4.4]]. Define
\[
R_\alpha(\eta)=
\frac{\operatorname{id}+\tau_\alpha\langle\eta,\alpha^\vee\rangle
 \sigma_\mu(s_\alpha)}
 {1+\tau_\alpha\langle\eta,\alpha^\vee\rangle}.
\]
The ordered product of these factors is exactly the
[[node:unitary_shimura.rank_one_weyl_operator|Weyl operator of (13.3)]]. Its ordinary domain is
\[
1+\tau_{\alpha_j}\langle w^{(j-1)}\nu,\alpha_j^\vee\rangle\ne0
\qquad(1\le j\le r).
\]
An ordinary value elsewhere means the value of a holomorphic representative
of the resulting meromorphic family, if such a representative exists.

**Corollary (ABPTV 13.19, assuming (13.12)).** For the trivial cover of the
linear group,
\[
T(w,\mu,\delta,\nu)=A(w,\sigma_\mu,\nu).
\]
For the nonlinear double cover with genuine pseudospherical inducing type,
\[
T(w,\mu,\delta,\nu)=\widetilde A(w,\sigma_\mu,\nu).
\]
The equalities hold meromorphically and at every common ordinary value.

**Proof.** [[result:13.18]] identifies the standard simple factor at
\(w^{(j-1)}\nu\) with \(R_{\alpha_j}(w^{(j-1)}\nu)\). This comparison
uses the actual Weyl action of [[result:10.5]]. Its two-pi rotation is the
identity in the linear case. In the genuine covering case the original
rank-one map and its kernel action determine whether the coefficient is
one or two. These simple-factor formulas, including the metaplectic
distinction, are proved rather than assumed.

The accepted factorization theorem gives
\[
\begin{aligned}
T(w,\mu,\delta,\nu)
&=T(s_{\alpha_r},\mu,w^{(r-1)}\delta,w^{(r-1)}\nu)
 \circ\cdots\circ T(s_{\alpha_1},\mu,\delta,\nu)\\
&=R_{\alpha_r}(w^{(r-1)}\nu)\circ\cdots\circ R_{\alpha_1}(\nu).
\end{aligned}
\]
The second line is the appropriate definition (13.3), proving both
ordinary formulas on the displayed domain.

The excluded set is a finite union of affine hyperplanes, and the factors
are rational. This proves the meromorphic identity. For the precise
ordinary-value assertion, fix \(\nu\) and restrict to \(t\mapsto t\nu\).
Every denominator has the form \(1+t a_j\), hence has at most one zero.
Thus both expressions agree on a punctured neighborhood of every point
of this line. Every linear evaluation of the rational product is
meromorphic: distribute each successive factor to obtain finite sums
of rational scalar multiples of fixed vectors. If two representatives
are holomorphic at \(\nu\), their restrictions to the line are continuous
at \(t=1\) and agree on a punctured neighborhood of one. Uniqueness of
limits gives equality at one. This includes all common removable values.
This completes the proof. \(\square\)

The same reduced expression is used on both sides. The proof does not
assume an independent braid-relation theorem. Applied to two expressions,
the accepted factorization identifies both with the same standard operator.

### Lean verification

Both supporting sources and the complete single-file proof passed Lean 4.33.0. All eleven transitive-axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`. The accepted factorization (13.12) is a theorem hypothesis, not a custom axiom or an admitted proof. The first complete draft is preserved in `lean/tmp/cor1319/draft/`; the final complete proof is `lean/tmp/cor1319/Complete.lean`. Exact source hashes and verification results are recorded in `lean/tmp/cor1319/verification.json`. No whole-project build is asserted.
