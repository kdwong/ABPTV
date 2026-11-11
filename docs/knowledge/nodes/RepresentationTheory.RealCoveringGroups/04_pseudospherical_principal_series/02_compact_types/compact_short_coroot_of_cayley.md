---
id: unitary_shimura.compact_short_coroot_of_cayley
title: Compact imaginary short coroots after simultaneous Cayley conjugation
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.highest_weight_spectral_comparison
  - unitary_shimura.long_root_compact_adjoint
  - unitary_shimura.central_double_cover_definition
  - unitary_shimura.rank_one_cover_factorization
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactShortCoroot
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryCorootConjugacy
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveredImaginaryCorootConjugacy
  declarations:
    - Langlands.RealCoveringGroups.noncompact_imaginary_root_of_normalized_cayley
    - Langlands.RealCoveringGroups.exists_compact_imaginary_short_coroot_of_normalized_cayley
    - Langlands.RealCoveringGroups.compact_short_coroot_eq_or_eq_neg_half_bracket_of_normalized_cayley
    - Langlands.RealCoveringGroups.exists_compactIdentity_conjugates_short_generator_of_cayley
    - Langlands.RealCoveringGroups.exists_compactIdentity_conjugates_prescribed_compact_short_coroot_of_cayley_plane
    - Langlands.RealCoveringGroups.exists_compactIdentity_conjugates_compact_short_coroot_of_cayley
    - Langlands.RealCoveringGroups.exists_compact_short_coroot_eq_signed_half_bracket_of_cayley
    - Langlands.RealCoveringGroups.exists_preimageIdentity_adjoint_eq_half_bracket_of_square
    - Langlands.RealCoveringGroups.exists_preimageIdentity_conjugates_compact_short_coroot_of_cayley
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
    - artifact: abptv-unitary-shimura-2007
      locator: Proof of Lemma 4.18, p. 714
---

# Compact imaginary short coroots after simultaneous Cayley conjugation

Let \(\mathfrak g\) be a finite-dimensional split real semisimple Lie
algebra, let \(\theta\) be a Cartan involution, and let
\(\mathfrak a\) be a split Cartan negated by \(\theta\). Let \(E,F,H\)
be the standard matrices
\[
E=\begin{pmatrix}0&1\\0&0\end{pmatrix},\quad
F=\begin{pmatrix}0&0\\1&0\end{pmatrix},\quad
H=\begin{pmatrix}1&0\\0&-1\end{pmatrix}.
\]
For every root \(j\), fix a nonzero real Lie algebra homomorphism
\(\varphi_j:\mathfrak{sl}_2(\mathbb R)\to\mathfrak g\) such that
\(\varphi_j(E)\in\mathfrak g_j\) and
\(\varphi_j(-A^{\mathsf T})=\theta\varphi_j(A)\) for every
\(A\in\mathfrak{sl}_2(\mathbb R)\). Put
\(X_j=\varphi_j(E)\), \(Y_j=\varphi_j(F)\), and \(H_j=j^\vee\).
The normalization identity gives \(\varphi_j(H)=H_j\); hence these
vectors form a real \(\mathfrak{sl}_2\)-triple satisfying
\[
H_j=j^\vee,\quad X_j\in\mathfrak g_j,\quad
Y_j\in\mathfrak g_{-j},\quad \theta X_j=-Y_j.
\]
Put \(Z_j=X_j-Y_j\). The involution on \(\mathfrak g_{\mathbb C}\)
is its complex-linear extension. For a finite root system \(R\), put
\[
\ell_R(j)=\sum_{\eta\in R}\langle j,\eta^\vee\rangle^2.
\]
This is the squared root length associated to the canonical positive
form. The [[node:unitary_shimura.highest_weight_spectral_comparison|Cayley root correspondence]]
preserves this length.

**Lemma.** Let \(c\) be a complex Lie algebra automorphism of
\(\mathfrak g_{\mathbb C}\) such that
\(\mathfrak b=c(\mathfrak a_{\mathbb C})\) is \(\theta\)-stable.
Let \(j\) be a root satisfying
\[
c(X_j)=X_j+iH_j+Y_j.
\]
The transported root of \(j\), characterized by its coroot
\(c(H_j)\), is noncompact imaginary. Its opposite is also noncompact
imaginary.

**Proof.** The nonzero vector \(c(X_j)\) belongs to the transported
root space. Since \(\theta H_j=-H_j\), \(\theta X_j=-Y_j\), and
\(\theta Y_j=-X_j\), one has \(\theta c(X_j)=-c(X_j)\).
The negative-eigenvector criterion in the preceding comparison entry
therefore proves that the transported root is noncompact imaginary.
The assertion about its opposite follows from the nondegenerate
Killing pairing of the two opposite root spaces. \(\square\)

**Proposition.** Retain the preceding Lie algebra, Cartan, involution,
and normalized triples, and suppose that the root system is irreducible
and is not of type \(G_2\). Let \(S\) be a finite strongly orthogonal
family of roots of maximal canonical squared length. Let
\(\gamma,\alpha,u,v\) be roots with \(u,v\in S\), \(u\ne v\),
satisfying
\[
u=\gamma+\alpha,\qquad v=-\gamma+\alpha,
\]
\[
\langle u,\gamma^\vee\rangle=2,\quad
\langle v,\gamma^\vee\rangle=-2,\quad
\langle u,\alpha^\vee\rangle=\langle v,\alpha^\vee\rangle=2,
\quad
\langle\alpha,u^\vee\rangle=\langle\alpha,v^\vee\rangle=1.
\]
Let \(c\) be a complex Lie algebra automorphism fixing
\(\bigcap_{j\in S}\ker j\) pointwise and satisfying
\[
c(H_j)=iZ_j,\qquad c(X_j)=X_j+iH_j+Y_j\quad(j\in S).
\]
Suppose that \(\mathfrak b=c(\mathfrak a_{\mathbb C})\) is
\(\theta\)-stable. Then there is a compact imaginary root \(\beta\)
of \(\mathfrak b\) such that
\[
\beta^\vee=\frac{i}{2}[Z_\gamma,Z_\alpha],\qquad
\ell_{R(\mathfrak b)}(\beta)=\ell_{R(\mathfrak a)}(\alpha).
\]

**Proof.** Put \(D=\tfrac12[Z_\gamma,Z_\alpha]\).
The normalized bracket identities give signs \(r,s\in\{1,-1\}\)
such that \(D=rZ_u-sZ_v\). The compact-plane eigenvector lemma shows
that \(x=1\otimes Z_\gamma-i\otimes Z_\alpha\) is nonzero, is fixed
by \(\theta\), and satisfies \([iD,x]=-2x\). The centralizer lemmas,
applied to \(Z_\gamma,Z_\alpha\), show that \(x\) centralizes the
common kernel of the transported roots \(u,v\).
The signed coroot lemma gives a root
\(\delta\in\{\alpha,-\alpha,\gamma,-\gamma\}\) with
\[
\delta=\tfrac12(ru-sv),\qquad
\delta^\vee=ru^\vee-sv^\vee.
\]
Its transported root \(\beta\) has coroot \(iD\).

Write \(u_c,v_c\) for the transported roots. By the preceding lemma,
both roots and their opposites are noncompact imaginary. The roots
\(U=ru_c\) and \(V=-sv_c\) are orthogonal noncompact imaginary
roots, and
\[
U+V=2\beta,\qquad U^\vee+V^\vee=\beta^\vee.
\]
Since \(\beta=(U+V)/2\), the root \(\beta\) is imaginary.
The common kernels of \(U,V\) and \(u_c,v_c\) coincide.
All Cartan integers in this root system lie between \(-2\) and
\(2\). The compactness criterion therefore applies to
\(\beta,U,V,x\) and proves that \(\beta\) is compact.

Finally, evaluating \(u=\gamma+\alpha\) on \(u^\vee\) gives
\(\langle\gamma,u^\vee\rangle=1\). The two Cartan-integer
ratios at \(u\) give \(2\ell(\gamma)=\ell(u)=2\ell(\alpha)\).
Thus \(\ell(\delta)=\ell(\alpha)\), and preservation of squared
lengths under the root correspondence proves the assertion.
\(\square\)

**Corollary.** Suppose that \(\mathfrak g\) is the Lie algebra of a
real Lie group \(G\) admitting a faithful smooth finite-dimensional
real matrix representation. Suppose that the involution is induced by
a smooth automorphism \(\Theta\) of \(G\), and put \(K=G^\Theta\).
Assume that the split root system is irreducible and not of type \(G_2\).
Retain the normalized homomorphisms, a family \(S\) of maximal-length
strongly orthogonal roots, and an automorphism \(c\) satisfying the
Cayley and stability conditions in the proposition.
Suppose that \(\alpha=(u+v)/2\), where
\(u,v\in S\) are distinct roots of squared length twice that of
\(\alpha\). There are \(k\in K^0\) and a compact imaginary root
\(\beta\) of \(c(\mathfrak a_{\mathbb C})\) such that
\[
\beta^\vee=\operatorname{Ad}(k)(iZ_\alpha),\qquad
\ell(\beta)=\ell(\alpha).
\]
Here \(K^0\) denotes the identity component, and the adjoint action
on \(\mathfrak g_{\mathbb C}\) is the complex-linear extension of
the real adjoint action.

**Proof.** The half-sum root lemma gives an orthogonal short root
\(\gamma\) satisfying \(u=\gamma+\alpha\), \(v=-\gamma+\alpha\)
and all six Cartan pairings in the proposition. By that proposition,
there is a compact imaginary root \(\beta\) with
\(\beta^\vee=i[Z_\gamma,Z_\alpha]/2\) and the required length.
The normalized double-bracket identity gives
\([Z_\gamma,[Z_\gamma,Z_\alpha]]=-4Z_\alpha\). The compact
quarter-angle rotation therefore supplies \(k\in K^0\) with
\(\operatorname{Ad}(k)Z_\alpha=[Z_\gamma,Z_\alpha]/2\).
Complex linearity gives the asserted coroot identity. \(\square\)

**Proposition.** Retain the hypotheses of the compact-coroot proposition,
including the six Cartan pairings for \(\gamma,\alpha,u,v\). Put
\(\mathfrak b=c(\mathfrak a_{\mathbb C})\), and let \(\delta\) be
a compact imaginary root of \(\mathfrak b\) such that
\[
\ell(\delta)=\ell(\alpha),\qquad
\delta^\vee\in\operatorname{span}_{\mathbb C}\{iZ_u,iZ_v\}.
\]
Then
\[
\delta^\vee=\frac{i}{2}[Z_\gamma,Z_\alpha]
\quad\text{or}\quad
\delta^\vee=-\frac{i}{2}[Z_\gamma,Z_\alpha].
\]

**Proof.** The earlier proposition gives a compact imaginary root
\(\beta\) with coroot \(i[Z_\gamma,Z_\alpha]/2\) and squared
length \(\ell(\alpha)\). The normalized bracket formula places
\(\beta^\vee\) in the span of \(iZ_u,iZ_v\). The transported roots
\(u_c,v_c\) have coroots \(iZ_u,iZ_v\), respectively, and are
orthogonal noncompact imaginary roots. The six Cartan pairings and
invariance of root length give
\[
\ell(u_c)=\ell(v_c)=2\ell(\beta).
\]
The uniqueness proposition for a common coroot plane in the preceding
comparison entry therefore gives
\(\delta^\vee=\pm\beta^\vee\), as required. \(\square\)

**Corollary.** Retain the group hypotheses of the earlier corollary and
let \(\delta\) be any compact imaginary root at the same Cayley
Cartan satisfying
\[
\ell(\delta)=\ell(\alpha),\qquad
\delta^\vee\in\operatorname{span}_{\mathbb C}\{iZ_u,iZ_v\}.
\]
There is \(k\in K^0\) such that
\[
\delta^\vee=\operatorname{Ad}(k)(iZ_\alpha)
\quad\text{or}\quad
\delta^\vee=-\operatorname{Ad}(k)(iZ_\alpha).
\]

**Proof.** The half-sum root lemma supplies \(\gamma\) with the six
Cartan pairings. Apply the preceding proposition to \(\delta\).
The normalized double-bracket identity and the compact quarter-angle
rotation give \(k\in K^0\) with
\(\operatorname{Ad}(k)Z_\alpha=[Z_\gamma,Z_\alpha]/2\).
Complex linearity proves the assertion. \(\square\)

**Proposition.** Let \(\mathfrak g,\theta,\mathfrak a,\varphi_j\)
satisfy the Lie algebra and normalization hypotheses above. Suppose that
the split root system is irreducible and not of type \(G_2\), that
\(S\) consists of strongly orthogonal roots of maximal squared length,
and that \(c\) satisfies the three Cayley conditions with
\(\mathfrak b=c(\mathfrak a_{\mathbb C})\) invariant. For every compact
imaginary strictly short root \(\delta\) of \(\mathfrak b\), there are
roots \(\alpha,\gamma\) of \(\mathfrak a\) such that
\[
\ell(\alpha)=\ell(\delta),\qquad \theta Z_\gamma=Z_\gamma,
\qquad [Z_\gamma,[Z_\gamma,Z_\alpha]]=-4Z_\alpha,
\]
and
\[
\delta^\vee=\frac{i}{2}[Z_\gamma,Z_\alpha]
\quad\text{or}\quad
\delta^\vee=-\frac{i}{2}[Z_\gamma,Z_\alpha].
\]

**Proof.** The imaginary-root coordinate expansion, unequal-length
lemma, and two-coordinate theorem supply supporting roots \(u,v\in S\)
and a half-sum root \(\alpha=(u+v)/2\) of the same length as
\(\delta\). The polarization and coroot correspondence place
\(\delta^\vee\) in the span of \(iZ_u,iZ_v\). The normalized
short-string lemma supplies \(\gamma\) with the required Cartan
pairings. The prescribed-plane half-bracket proposition gives the
coroot equality up to sign, and the normalized bracket identities give
the double-bracket relation. Finally, negative-transpose compatibility
fixes every normalized compact generator under \(\theta\).
\(\square\)
**Theorem.** Let \(G,\Theta,\theta,\mathfrak a,\varphi_j,Z_j\)
satisfy the group and normalization hypotheses stated above, and put
\(K=G^\Theta\). Suppose that the split root system is irreducible
and not of type \(G_2\). Let \(S\) be a finite strongly orthogonal
family of roots of maximal canonical squared root length. Let \(c\)
be a complex Lie algebra automorphism fixing
\(\bigcap_{j\in S}\ker j\) pointwise and satisfying
\[
c(H_j)=iZ_j,\qquad c(X_j)=X_j+iH_j+Y_j\qquad(j\in S).
\]
Suppose that \(\mathfrak b=c(\mathfrak a_{\mathbb C})\) is
\(\theta\)-stable. For every compact imaginary root
\(\delta\) of \(\mathfrak b\) whose
squared length is strictly smaller than that of some root of
\(\mathfrak b\), there are a split root \(\alpha\) and \(k\in K^0\)
such that
\[
\ell(\alpha)=\ell(\delta),\qquad
\delta^\vee=\operatorname{Ad}(k)(iZ_\alpha)
\quad\text{or}\quad
\delta^\vee=-\operatorname{Ad}(k)(iZ_\alpha).
\]

**Proof.** The preceding Lie algebra proposition supplies roots
\(\alpha,\gamma\) with \(\ell(\alpha)=\ell(\delta)\),
\([Z_\gamma,[Z_\gamma,Z_\alpha]]=-4Z_\alpha\), and
\(\delta^\vee=\pm i[Z_\gamma,Z_\alpha]/2\). The compact
quarter-angle rotation gives \(k\in K^0\) with
\(\operatorname{Ad}(k)Z_\alpha=[Z_\gamma,Z_\alpha]/2\).
Complex linearity proves the assertion. \(\square\)

**Lemma.** Let \(p:\widetilde G\to G\) be a smooth central double cover
of finite-dimensional real Lie groups, let \(\Theta\) be a smooth
automorphism of \(G\) with smooth inverse, and put
\(K=G^\Theta\), \(\widetilde K=p^{-1}(K)\). Suppose that \(G\)
admits a faithful smooth real matrix representation. Let
\(Z,X\in\operatorname{Lie}(\widetilde G)\) satisfy
\[
d\Theta(dp(Z))=dp(Z),\qquad [Z,[Z,X]]=-4X.
\]
There is \(k\in\widetilde K^0\) such that
\[
\operatorname{Ad}(k)X=\tfrac12[Z,X].
\]

**Proof.** Compose \(p\) with the faithful representation of \(G\).
Its kernel is the two-element kernel of \(p\), so the finite-kernel
exponential adjoint formula applies in \(\widetilde G\). Put
\(Y=Z/2\). Then \((\operatorname{ad}Y)^2X=-X\), and evaluation at
\(t=\pi/2\) gives the required identity for
\(k=\exp(\pi Z/4)\). Naturality of the exponential and the condition
on \(dp(Z)\) show that \(p(\exp(tZ))\in K\) for every real \(t\).
Thus the entire path \(t\mapsto\exp(tZ)\) lies in \(\widetilde K\)
and joins \(k\) to the identity. \(\square\)

**Theorem.** Let \(p:\widetilde G\to G\) be a smooth central double
cover of finite-dimensional real Lie groups with semisimple Lie algebras.
Suppose that \(G\) admits a faithful smooth real matrix representation.
Let \(\Theta\) be a smooth automorphism of \(G\) with smooth inverse
whose differential is a Cartan involution. Put
\(K=G^\Theta\), \(\widetilde K=p^{-1}(K)\), and let
\(\vartheta\) be the Lie algebra automorphism determined by
\[
dp\circ\vartheta=d\Theta\circ dp.
\]
Let \(\mathfrak a\) be a split Cartan subalgebra of
\(\operatorname{Lie}(\widetilde G)\) negated by \(\vartheta\), and
retain the normalized homomorphisms \(\varphi_j\) with negative-transpose
compatibility for \(\vartheta\). Assume that the split root system is
irreducible and not of type \(G_2\). Let \(S\) be a strongly orthogonal
family of maximal-length roots, and let \(c\) satisfy the three
Cayley conditions with \(\mathfrak b=c(\mathfrak a_{\mathbb C})\)
invariant under \(\vartheta\).
For every compact imaginary strictly short root \(\delta\) of
\(\mathfrak b\), there are a split root \(\alpha\) and
\(k\in\widetilde K^0\) such that
\[
\ell(\alpha)=\ell(\delta),\qquad
\delta^\vee=\operatorname{Ad}(k)(iZ_\alpha)
\quad\text{or}\quad
\delta^\vee=-\operatorname{Ad}(k)(iZ_\alpha).
\]

**Proof.** The differential \(dp\) is the Lie algebra isomorphism of
the original covering projection. Naturality of the Killing form shows
that \(\vartheta\) is a Cartan involution. The Lie algebra half-bracket
proposition supplies roots \(\alpha,\gamma\) of the required length,
with \(\vartheta Z_\gamma=Z_\gamma\),
\([Z_\gamma,[Z_\gamma,Z_\alpha]]=-4Z_\alpha\), and
\(\delta^\vee=\pm i[Z_\gamma,Z_\alpha]/2\).
The compatibility equation gives
\(d\Theta(dp(Z_\gamma))=dp(Z_\gamma)\). Apply the preceding
covered rotation lemma to \(Z_\gamma,Z_\alpha\). Its conjugating
element belongs to \(\widetilde K^0\), and complex linearity proves
the assertion. \(\square\)

