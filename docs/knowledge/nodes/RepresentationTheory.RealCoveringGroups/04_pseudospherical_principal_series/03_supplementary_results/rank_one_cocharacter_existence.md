---
id: unitary_shimura.rank_one_cocharacter_existence
title: The algebraic diagonal cocharacter of a rank-one Lie homomorphism
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- tori.general_linear_weight_cocharacter
- tori.cocharacter_real_points
- unitary_shimura.sl2_compact_generator_period
- unitary_shimura.affine_rank_one_integration
- unitary_shimura.rank_one_coroot_comparison
- affine_group_schemes.real_points_linear_representation
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Integration following equation (4.3), p. 710; the diagonal coroot comparison immediately before (4.7), p. 711
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRankOneCocharacter
  declarations:
  - Langlands.RealCoveringGroups.existsUnique_rankOne_cocharacter
verification:
  statement: accepted
  proof: accepted
  alignment: pending
---

# The algebraic diagonal cocharacter of a rank-one Lie homomorphism

Let \(\mathbf G\) be a real affine algebraic group. Give its original
real-point group \(G=\mathbf G(\mathbb R)\) the regular-function topology
and a compatible finite-dimensional real Lie structure without boundary.
Put
\[
H=\begin{pmatrix}1&0\\0&-1\end{pmatrix}.
\]

**Theorem.** For every real Lie algebra homomorphism
\(\varphi:\mathfrak{sl}_2(\mathbb R)\to\operatorname{Lie}(G)\),
there exists a unique algebraic cocharacter
\(\lambda:\mathbb G_{m,\mathbb R}\to\mathbf G\) satisfying
\[
d(\lambda_{\mathbb R})_1(1)=\varphi(H).
\]
For the unique smooth integration
\(\Phi:\mathrm{SL}_2(\mathbb R)\to G\) of \(\varphi\), one has
\[
\Phi\begin{pmatrix}x&0\\0&x^{-1}\end{pmatrix}
=\lambda_{\mathbb R}(x)
\qquad(x\in\mathbb R^\times).
\]

**Proof.** Choose a faithful algebraic representation \(\rho:\mathbf G\hookrightarrow\operatorname{GL}(V)\) that is a closed immersion. In the resulting finite-dimensional real representation of \(\mathfrak{sl}_2(\mathbb R)\), the diagonal generator \(H\) has a basis of eigenvectors \(v_i\) with integral eigenvalues \(m_i\). Let \(c\) be the cocharacter of \(\operatorname{GL}(V)\) given by \(c(x)v_i=x^{m_i}v_i\). For every \(t\in\mathbb R\), naturality of the Lie group exponential gives
\[
c_{\mathbb R}(e^t)
=\exp\bigl(t\,d\rho_1(\varphi(H))\bigr)
=\rho_{\mathbb R}\bigl(\exp_G(t\varphi(H))\bigr).
\]
Each function in the ideal of the closed image of \(\rho\) therefore pulls back along \(c\) to a Laurent polynomial vanishing on all positive real numbers. Such a Laurent polynomial is zero. Consequently \(c\) factors through the closed immersion as a morphism \(\lambda:\mathbb G_{m,\mathbb R}\to\mathbf G\). Since the closed immersion is a monomorphism and \(c\) respects multiplication and the identity, \(\lambda\) is a cocharacter.

Injectivity on real points gives \(\lambda_{\mathbb R}(e^t)=\exp_G(t\varphi(H))\). Differentiating at \(t=0\) gives \(d(\lambda_{\mathbb R})_1(1)=\varphi(H)\). Any other cocharacter with the same differential gives the same one-parameter subgroup after composition with \(t\mapsto e^t\), by uniqueness of one-parameter subgroups with given derivative. Since the positive real points are Zariski dense in \(\mathbb G_{m,\mathbb R}\), the cocharacters coincide.

The [[node:unitary_shimura.affine_rank_one_integration|rank-one integration theorem]] gives the unique smooth integration \(\Phi\). The [[node:unitary_shimura.rank_one_coroot_comparison|diagonal comparison]] applies to \(\lambda\) and \(\Phi\) because their derivatives agree on the diagonal generator. It gives the asserted equality on every nonzero real diagonal parameter. \(\square\)

**Relation to ABPTV.** This supplies the algebraic diagonal needed in the
integration and coroot discussion following (4.3), p. 710, and before
(4.7), p. 711. It is an auxiliary theorem, without a separate number in
ABPTV.

## Place in Section 4

This general existence assertion is supplementary to the selected root-rotation proof. That proof starts with the original algebraic coroot and requires its differential comparison A1.2. Constructing an algebraic cocharacter for an arbitrary rank-one Lie homomorphism does not by itself identify that cocharacter with the original coroot.
