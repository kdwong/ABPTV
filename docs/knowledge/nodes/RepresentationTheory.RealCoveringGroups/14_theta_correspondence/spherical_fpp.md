---
id: unitary_shimura.spherical_fpp
title: The Fundamental Parallelepiped Bound for Spherical Unitarity
kind: theorem
status: blocked
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.distinguished_unitarity_criterion
- unitary_shimura.normalized_rank_one_scalars
verification:
  statement: accepted
  proof: gap
  alignment: pending
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.OriginalSphericalFPP
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.ReducedFactors
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.CanonicalFPP
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.OriginalCartanRankOne
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.OriginalCartanCoordinates
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.ReducedWordDomain
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.SplitLinearFPP
  declarations:
  - Langlands.RealCoveringGroups.SphericalFPP
  - Langlands.RealCoveringGroups.reducedWeylFactors
  - Langlands.RealCoveringGroups.canonical_cartan_fpp_obstruction
  - Langlands.RealCoveringGroups.original_cartan_rank_one_of_section13
  - Langlands.RealCoveringGroups.exists_original_cartan_coordinates
  - Langlands.RealCoveringGroups.nonneg_coroot_argument_of_reduced_product
  - Langlands.RealCoveringGroups.sphericalFPP_split_linear
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 13, equations (13.9), (13.12), and (13.15)(a), Theorem 13.10 and Lemma 13.13; application to Lemma 14.6, pp. 745-746
generality:
  reviewed: true
  prompt: Does the argument concern the original spherical representations in every split finite root type, with the original form and coroot normalizations?
  verdict: The finite-root-system obstruction is verified uniformly, including exceptional types. The original principal-series forms, rank-one Cartan comparison, and geometric parameter comparison are verified separately. Their simultaneous application to the original spherical family with only the agreed Section 13 admissions remains unfinished. The earlier conditional theorem does not establish the complete assertion under those admissions.
tags:
- unitary-shimura
- abptv
---

# The Fundamental Parallelepiped Bound for Spherical Unitarity

**Verification correction (21 November 2026).** The current formal deduction
retains additional operator conditions whose discharge under the agreed
hypotheses has not yet been verified. These conditions are proof obligations,
not additional admitted results. The earlier claim of completion under the
agreed hypotheses is withdrawn pending that work.

Let \(G\) be a split real reductive linear group in the setting of ABPTV.
Fix a minimal parabolic subgroup \(MAN\), a maximal compact subgroup
\(K\), and the associated split Cartan subalgebra \(\mathfrak a\).
Let \(\mathfrak a_s\) be its intersection with the derived Lie algebra,
let \(E=\mathfrak a_s^*\), and let \(\Delta\) be a simple system of
the reduced root system. Write \(W\) for the Weyl group and \(w_0\)
for its longest element. Let \(J_G(\lambda)\) denote the distinguished
irreducible spherical constituent of the original normalized principal series.

**Definition.** The fundamental parallelepiped in the dominant chamber is
\[
\mathcal F=\{\nu\in E:0\leq\langle\nu,\alpha^\vee\rangle\leq1
\text{ for every }\alpha\in\Delta\}.
\]
The predicate `SphericalFPP` asserts that the semisimple restriction of
every real dominant unitary original spherical parameter lies in
\(\mathcal F\). The original parameter space and its central directions
are retained. For a word \(s_{i_1}\cdots s_{i_k}\), the ordered roots
used in its factors are
\(\beta_j=s_{i_k}\cdots s_{i_{j+1}}\alpha_{i_j}\).
The function `reducedWeylFactors` records the pairs \((i_j,\beta_j)\).
These roots are positive when the word is reduced.

**Admitted prerequisites.** The original long-form criterion of Theorem
13.10 and the factorization (13.12) are the admitted Section 13 inputs.
The long-form Hermitian condition and the rank-one compact-multiplicity
comparison remain proof obligations in the present deduction. The latter
uses only nonnegative real arguments and the compact weights \(0,\pm2\),
whose scalars are \(1\) and \((1-z)/(1+z)\). The independently verified
scope of the scalar theorem is recorded in [[result:13.13]].

**Theorem.** For every real dominant original spherical parameter
\(\lambda\), unitarity of \(J_G(\lambda)\) implies
\[
\langle\lambda,\alpha^\vee\rangle\leq1
\qquad\text{for every }\alpha\in\Delta.
\]
The assertion holds for every finite reduced crystallographic type,
including exceptional types and unequal root lengths.

**Proof.** Put \(\nu=\lambda|_{\mathfrak a_s}\). The Killing form embeds
\(E_{\mathbb C}\) into the original compact multiplicity space
\(\operatorname{Hom}_M(\mathfrak g_{s,\mathbb C},\mathbb C)\).
Indeed, \(M\) centralizes the Cartan, and invariance and nondegeneracy
of the Killing form give equivariance and injectivity. For a normalized
root triple, put \(D=\tfrac12\operatorname{ad}(X_\alpha-X_{-\alpha})\).
On the Cartan,
\[
D^2H=-\tfrac12\alpha(H)\alpha^\vee,
\qquad D^3H=-DH.
\]
The resulting cyclic subspace has compact weights \(0,\pm2\).
Subject to the original rank-one comparison, the proved Section 13 scalars
give the literal Cartan restriction
\[
R_\alpha(z)=\frac{I+zs_\alpha}{1+z}.
\]
The Killing identification intertwines root and coroot reflections,
including unequal root lengths. Orthonormal coordinates for the pullback
of the original multiplicity inner product preserve positivity of its
restricted form. These comparisons are proved in the cited declarations.

Suppose that \(J_G(\lambda)\) is unitary and that
\(S=\{\alpha\in\Delta:\langle\nu,\alpha^\vee\rangle>1\}\)
is nonempty. Theorem 13.10 gives \(w_0\nu=-\nu\) and a nonnegative
initial long form. Let
\(\eta=\sum_{\alpha\in S}\varpi_\alpha\), where the fundamental
weights satisfy
\(\langle\varpi_\alpha,\beta^\vee\rangle=\delta_{\alpha\beta}\).
Opposition preserves \(S\), so \(\eta\ne0\) and \(w_0\eta=-\eta\).
Every \(\nu_t=\nu+t\eta\), \(t\geq0\), is dominant and opposing.

Let \(w_L\) be the longest element of the Levi with simple roots
\(\Delta\setminus S\), and write \(w_0=u w_L\) length additively.
For every positive coroot outside this Levi, positivity and integrality
of its simple-coroot coefficients give
\[
\langle\nu,\beta^\vee\rangle>1,
\qquad \langle\eta,\beta^\vee\rangle\geq1.
\]
The admitted factorization restricts on the Cartan to \(A(t)=B(t)C\),
where \(C\) is the fixed Levi matrix. The outside-Levi factors in
\(B(t)\) are invertible: their eigenvalues are \(1\) and
\((1-z)/(1+z)\), with \(z>1\). Thus \(A(t)\) has constant rank.
Every factor argument is nonnegative, as proved by the reduced-word
comparison. Formula (13.9) makes this continuous family Hermitian.

Every Levi factor fixes \(\eta\), and each factor in \(B(t)\) tends
to its reflection. Consequently
\[
A(t)\eta\longrightarrow u\eta=-\eta.
\]
The positive and negative indices of a continuous Hermitian family of
constant rank are locally constant. Hence the nonnegativity of \(A(0)\)
would imply \(A(t)\geq0\) for all \(t\geq0\). This contradicts
\(\langle\eta,A(t)\eta\rangle\longrightarrow-\|\eta\|^2<0\).
The proof includes singular long forms at reducibility parameters.
Only the Cartan restriction is asserted to have constant rank; the full
adjoint representation is not required to be petite. \(\square\)

The application to complex orthogonal parameters is
[[node:unitary_shimura.orthogonal_spherical_bound|Lemma 14.6]]. The mathematical and
verification review is [recorded separately](../../../reviews/spherical-fpp-lemma-14-6-2026-11-21.md).
