---
id: unitary_shimura.metaplectic_coordinate_bound
title: The Metaplectic Coordinate Bound of Lemma 14.8
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.normalized_principal_series
- unitary_shimura.distinguished_constituent_actions
- unitary_shimura.metaplectic_determinant_twists
- unitary_shimura.weyl_operator_comparison
- unitary_shimura.petite_simple_intertwiner
- unitary_shimura.compact_multiplicity_weyl_action
- unitary_shimura.invariant_hermitian_forms
- unitary_shimura.normalized_rank_one_scalars
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.MetaplecticPrincipalSeriesBound
  declarations:
  - Langlands.RealCoveringGroups.lemma148_original_metaplectic
  - Langlands.RealCoveringGroups.lemma148_original_first_real_coordinate_le
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 14.8 and its proof, pp. 746-747
generality:
  reviewed: true
  prompt: Are the original actions, both signs, complex parameters, ordinary operator domain, and weak endpoints
    retained?
  verdict: The original connected symplectic covers, genuine inducing characters, distinguished subquotients, real
    factors, both signs, canonical ordinary values at zero, and weak endpoints are retained. The full Theorem 13.10
    form construction proves long-form Hermitian symmetry through the original Haar trace. The verified Proposition
    13.18 proves the associated-root simple factor. Neither comparison is an additional admission; the full orthogonal
    conclusion of Lemma 14.6 is not a prerequisite.
tags:
- unitary-shimura
- abptv
---

# The Metaplectic Coordinate Bound of Lemma 14.8

**Verification (22 November 2026).** Both original principal-series
conclusions passed the corrected focused check. Their axiom reports contain
only `propext`, `Classical.choice`, and `Quot.sound`. The required operator
identities are derived from the agreed Section 13 prerequisites. The full
project build remains a separate publication requirement.

Let \(\operatorname{Mp}(2n,\mathbb R)\) be the metaplectic double cover
of \(\operatorname{Sp}(2n,\mathbb R)\), and let
\(J(\widetilde\delta,\nu)\) be its distinguished genuine pseudospherical
constituent with parameter \(\nu\in\mathbb C^n\). The two choices of
\(\widetilde\delta\) have distinguished compact types
\(\det^{1/2}\) and \(\det^{-1/2}\), respectively.
The connected double covers, their covering projections, and their genuine
inducing types are prescribed. The principal declarations use the original
`normalizedPrincipalSeries`, its differentiated Lie action, and
`IsUnitarizableDistinguishedConstituent`; the operator space is the actual
`CompactMultiplicity` of the real metaplectic factor.

Unitarizability means existence of a positive definite Hermitian form
invariant under the original compact action and skew invariant under
the original real Lie algebra action.

**Prescribed comparisons.** The real factor in the Levi centralizing
the imaginary parameter is supplied with its inherited real coordinates.
Write \(\widetilde M\) for the finite Cartan and \(\mu\) for the
specified petite compact type. Its multiplicity space is
\(\operatorname{Hom}_{\widetilde M}(\mu|_{\widetilde M},\widetilde\delta)\),
with the normalized Weyl action of Section 10.
Its associated linear root system is of type \(B_m\), with simple-coroot
pairings \(x_i-x_{i+1}\) and \(2x_m\). These pairings are proved from
the actual type-\(B_m\) coordinate root set. For the plus sign, the
original petite compact type of highest weight
\((1/2,\ldots,1/2,-3/2)\) has multiplicity representation isomorphic
to the complexified reflection representation by Lemma 12.5. For the
minus sign, use the dual compact type. The formal deduction is quantified
over these prescribed original actions and the complex-linear Weyl
equivariant identification of their reflection multiplicity; it does not
assert a new construction of those actions or of that identification.

**Admitted prerequisites.** The implication (8.3)(a)--(b) passes
unitarity to this real factor. The normalized-form criterion of Theorem
13.10 and factorization (13.12) are the admitted Section 13 inputs.
The original invariant-form construction in Theorem 13.10, together with
compact Frobenius reciprocity and the positive Haar pairing, proves the
Hermitian symmetry of the long multiplicity form. Proposition 13.18,
proved from the original rank-one integral, gives the associated-root
simple factor. Its canonical ordinary value is retained at zero. Neither
(13.9) nor an independent scalar comparison is an additional admission.
Neither Lemma 14.8 nor Fact 0(b) is assumed.

**Lemma (ABPTV, Lemma 14.8).** Suppose
that exactly the first \(m\geq1\) coordinates of \(\nu\) are real and
that \(\nu_1\geq\cdots\geq\nu_m\geq0\). If
\[
\nu_m>\frac12
\quad\text{or}\quad
\nu_i-\nu_{i+1}>1\quad\text{for some }1\leq i<m,
\]
then \(J(\widetilde\delta,\nu)\) is not unitarizable.

**Proof.** Suppose that the original constituent is unitarizable.
The Section 8 implication gives a unitary real metaplectic factor
with coordinates \(x_i=\nu_i\), \(1\leq i\leq m\).
Let \(E\) be its prescribed petite multiplicity space, let \(c\)
be its positive definite compact multiplicity inner product, and let
\(T(q)\) denote its normalized long operator at a real parameter \(q\).
Theorem 13.10 gives opposition of the parameter and
\(c(v,T(q)v)\geq0\) for every \(v\in E\).

For every real dominant parameter satisfying opposition, the same theorem
constructs an invariant Hermitian form \(B\) on the original principal
series by insertion of its original long intertwiner in the Haar pairing.
Let \(F\) be the inverse compact Frobenius isomorphism and let \((u_j)\)
be a basis of the original compact representation. The verified trace
comparison gives
\[
c(f,T(q)g)=\sum_j B(Ff(u_j),Fg(u_j)).
\]
Hermitian symmetry of \(B\) therefore proves Hermitian symmetry of this
same long multiplicity form, including degenerate forms.

Choose the Weyl equivariant identification of \(E\) with the
complexified reflection representation supplied above. Pulling \(c\)
back along this identification and choosing an orthonormal basis gives
an isometry from a coordinate space onto \(E\); no isometry condition
on the original identification is required. For each root, write \(S_\alpha(s)\) for the original normalized
rank-one family and \(\kappa_\alpha\in\{0,1/2\}\) for its
nonmetaplectic or metaplectic minimal weight. Proposition 13.18 gives
\[
S_\alpha((1-\kappa_\alpha)z)
 =\frac{1+z\sigma(s_\alpha)}{1+z}\qquad(z\geq0).
\]
This equality is proved at the canonical ordinary meromorphic values;
in particular it includes zero. It identifies every simple factor in these coordinates with
the normalized reflection factor used in the proof of Lemma 14.6.
The reduced-word coroot arguments are nonnegative on dominant real
parameters. Consequently the ordinary comparisons suffice for every
factor in (13.12).

Apply the proved finite reflection obstruction
`reflection_multiplicity_fpp_obstruction`, which is the argument used in
the proof of Lemma 14.6, to this same Hermitian long form. It follows that
\(x_i-x_{i+1}\leq1\) for every \(i<m\) and \(2x_m\leq1\).
Either stated strict inequality contradicts these conclusions.
The argument applies to either prescribed pseudospherical sign.
This completes the proof. \(\square\)

**Corollary.** Under the same comparisons, a unitary constituent satisfies
\[
\nu_1\leq m-\frac12\leq n-\frac12.
\]

**Proof.** The preceding lemma gives \(\nu_m\leq1/2\) and
\(\nu_i-\nu_{i+1}\leq1\). Sum the latter inequalities and telescope:
\(\nu_1\leq(m-1)+\nu_m\leq m-1/2\).
Since \(m\leq n\), the second inequality follows. \(\square\)

**Remark.** For a Hermitian operator, failure of nonnegativity gives
a vector with strictly negative real diagonal value. Indeed, Hermitian
symmetry makes every diagonal value real. If none were negative, all
would be nonnegative. Thus the obstruction includes singular long
operators and is not a consequence merely of a radical. No part of
Theorem 14.2 is used in this deduction.
