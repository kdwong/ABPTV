---
id: unitary_shimura.highest_weight_spectral_comparison
title: Highest-weight inequalities and the spectral bound
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.compact_type_level
  - unitary_shimura.periodic_compact_spectrum
  - unitary_shimura.linear_pseudospherical_criteria
  - unitary_shimura.self_centralizing_compact_root_span
  - unitary_shimura.strongly_orthogonal_rotations
  - unitary_shimura.central_double_cover_definition
  - unitary_shimura.covering_subgroups
  - unitary_shimura.rank_one_cover_factorization
  - unitary_shimura.compact_adjoint_conjugacy
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.HighestWeightLevel
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneCayleyConjugation
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedCompactConstituentLevel
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CayleyCartanRoot
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexSplitCartan
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SimultaneousCayleyCartan
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryCorootConjugacy
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ShortRootRankTwo
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactShortRootPlane
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactAdjointConjugacy
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveredImaginaryCorootConjugacy
  declarations:
    - Langlands.RealCoveringGroups.weight_abs_le_iff_highestWeight_le
    - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_iff_highestWeight_le
    - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_iff_highestWeight_le_of_signed_spectrum
    - Langlands.RealCoveringGroups.spectralBound_iff_of_subrepresentation_and_signed_translates
    - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_iff_of_signed_component_rotations
    - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_iff_of_normalized_compact_constituent
    - Langlands.RealCoveringGroups.exists_lieEquiv_cayley_of_sl2Triple
    - Langlands.RealCoveringGroups.exists_lieEquiv_cayley_of_commuting_sl2Triples
    - Langlands.RealCoveringGroups.exists_sl2_cayley_conjugation
    - Langlands.RealCoveringGroups.exists_sl2_unitary_conjugation
    - Langlands.RealCoveringGroups.isCartanSubalgebra_map_lieEquiv
    - Langlands.RealCoveringGroups.exists_rootEquiv_of_complexCartan_map
    - Langlands.RealCoveringGroups.exists_root_detected_by_compact_eigenvector
    - Langlands.RealCoveringGroups.imaginary_root_is_compact_of_ne_neg
    - Langlands.RealCoveringGroups.opposite_root_is_noncompact_of_imaginary_noncompact
    - Langlands.RealCoveringGroups.eq_zero_of_rootSpace_coroot_value_four
    - Langlands.RealCoveringGroups.opposite_root_is_compact_of_imaginary_compact
    - Langlands.RealCoveringGroups.noncompact_imaginary_root_of_compact_short_and_noncompact_long
    - Langlands.RealCoveringGroups.exists_transported_root_of_sl2Triple
    - Langlands.RealCoveringGroups.root_isImaginary_and_noncompact_of_neg_eigenvector
    - Langlands.RealCoveringGroups.exists_noncompact_imaginaryCoroot_of_cayley
    - Langlands.RealCoveringGroups.eigenspace_ad_coroot_two_eq_rootSpace_of_maximal_length
    - Langlands.RealCoveringGroups.isKilling_complexification
    - Langlands.RealCoveringGroups.complexifiedLieSubalgebra
    - Langlands.RealCoveringGroups.isCartanSubalgebra_complexifiedLieSubalgebra
    - Langlands.RealCoveringGroups.exists_realCartan_of_complexifiedSubmodule
    - Langlands.RealCoveringGroups.complexificationLieEquiv
    - Langlands.RealCoveringGroups.complexificationLieEquiv_mem_complexifiedLieSubalgebra
    - Langlands.RealCoveringGroups.complexifiedLieSubalgebra_linearMap_eq_zero_of_one_tmul
    - Langlands.RealCoveringGroups.complexifiedLieSubalgebra_map_lieEquiv
    - Langlands.RealCoveringGroups.complexificationLieEquiv_commutes
    - Langlands.RealCoveringGroups.exists_real_root_of_cayleyCartan_root
    - Langlands.RealCoveringGroups.exists_complexified_root_of_sl2Triple
    - Langlands.RealCoveringGroups.exists_noncompact_imaginaryCoroot_of_real_cayley
    - Langlands.RealCoveringGroups.exists_real_sl2Triple_of_conjugate_complex_sl2Triple
    - Langlands.RealCoveringGroups.exists_real_smul_of_complex_ad_eigenspace
    - Langlands.RealCoveringGroups.conjugate_parts_mem_opposite_rootSpace
    - Langlands.RealCoveringGroups.exists_normalized_conjugate_root_triple
    - Langlands.RealCoveringGroups.exists_real_sl2Triple_of_maximal_noncompact_imaginaryCoroot
    - Langlands.RealCoveringGroups.exists_cayleyCartan_rootEquiv_preserves_length
    - Langlands.RealCoveringGroups.exists_cayley_realCartan_of_stronglyOrthogonal
    - Langlands.RealCoveringGroups.vanishes_commonRootKernel_iff_eq_sum
    - Langlands.RealCoveringGroups.card_nonzero_coroot_coordinates_of_double_rootLength
    - Langlands.RealCoveringGroups.exists_two_signed_root_coordinates_of_double_rootLength
    - Langlands.RealCoveringGroups.imaginary_root_coordinates_of_cayley
    - Langlands.RealCoveringGroups.exists_cayley_realCartan_with_imaginary_root_coordinates
    - Langlands.RealCoveringGroups.exists_cayley_realCartan_fixes_commonRootKernel
    - Langlands.RealCoveringGroups.centralizes_commonRootKernel_of_cayley
    - Langlands.RealCoveringGroups.exists_fundamentalCartan_of_normalized_split_roots
    - Langlands.RealCoveringGroups.exists_fundamentalCartan_with_prescribed_maximal_root
    - Langlands.RealCoveringGroups.exists_compactIdentity_conjugates_maximal_noncompact_coroot
    - Langlands.RealCoveringGroups.exists_compactIdentity_conjugates_maximal_split_generator
    - Langlands.RealCoveringGroups.exists_stronglyOrthogonal_long_pair_of_double_rootLength
    - Langlands.RealCoveringGroups.exists_normalized_short_string_brackets
    - Langlands.RealCoveringGroups.exists_brackets_normalizedShortGenerators
    - Langlands.RealCoveringGroups.exists_short_string_of_half_sum_orthogonal_long_roots
    - Langlands.RealCoveringGroups.coroot_eq_add_of_root_half_sum
    - Langlands.RealCoveringGroups.exists_root_coroot_eq_signed_long_sum
    - Langlands.RealCoveringGroups.root_eq_of_pairing_two_in_orthogonal_root_plane
    - Langlands.RealCoveringGroups.exists_signs_of_half_length_in_orthogonal_root_plane
    - Langlands.RealCoveringGroups.compact_short_coroot_eq_or_eq_neg_in_orthogonal_root_plane
    - Langlands.RealCoveringGroups.root_plane_of_coroot_plane
    - Langlands.RealCoveringGroups.root_plane_iff_coroot_plane
    - Langlands.RealCoveringGroups.exists_root_half_sum_of_signed_half_sum
    - Langlands.RealCoveringGroups.rootLength_eq_two_mul_of_lt_of_isNotG2
    - Langlands.RealCoveringGroups.compact_short_coroot_eq_or_eq_neg_of_common_long_coroot_plane
    - Langlands.RealCoveringGroups.compact_short_root_of_eigenvector_in_orthogonal_plane
    - Langlands.RealCoveringGroups.exists_fixed_minus_two_eigenvector_of_compact_plane
    - Langlands.RealCoveringGroups.exists_brackets_normalizedShortGenerators_both
    - Langlands.RealCoveringGroups.exists_fixed_eigenvector_of_normalizedShortGenerators
    - Langlands.RealCoveringGroups.normalizedRootGenerator_centralizes_orthogonal_plane_complement
    - Langlands.RealCoveringGroups.exists_fixed_eigenvector_centralizing_commonRootKernel_of_cayley
    - Langlands.RealCoveringGroups.exists_lieAdjoint_maps_selfCentralizing_subalgebras
    - Langlands.RealCoveringGroups.exists_compactIdentity_maps_fundamentalCartan
    - Langlands.RealCoveringGroups.exists_compactIdentity_adjoint_eq_half_bracket_of_square
    - Langlands.RealCoveringGroups.exists_compactIdentity_conjugates_short_generator_to_signed_long_sum
    - Langlands.RealCoveringGroups.centralizes_fixedPart_iff_mem_of_selfCentralizing_fixedPart
    - Langlands.RealCoveringGroups.exists_preimageIdentity_maps_fundamentalCartan
    - Langlands.RealCoveringGroups.exists_preimageIdentity_conjugates_maximal_split_generator
    - Langlands.RealCoveringGroups.exists_preimageIdentity_lieAdjoint_mem_of_splitCartan
    - Langlands.RealCoveringGroups.exists_preimageIdentity_conjugates_maximal_noncompact_coroot
verification:
  statement: accepted
  proof: accepted
  alignment: pending
source:
  spans:
    - artifact: abptv-unitary-shimura-2007
      locator: Lemma 4.18 and its proof, p. 714
---

# Highest-weight inequalities and the spectral bound

**Proposition.** Let \(X\) be a real vector space, let \(P\subseteq X^*\)
be the set of positive roots under consideration, and let \(\Omega\subseteq
X^*\) be a set of weights containing \(\lambda\). Suppose that
\(\lambda-\mu\) is a nonnegative integral sum of elements of \(P\) for
every \(\mu\in\Omega\). Let \(D\subseteq X\) be stable under negation.
Suppose that for every \(x\in D\) there is a \(y\in D\) satisfying
\(\alpha(y)\geq0\) for every \(\alpha\in P\), such that each value
\(\mu(x)\), for \(\mu\in\Omega\), occurs as a value \(\nu(y)\) for
some \(\nu\in\Omega\). Then, for every real \(k\), the bounds
\[
|\mu(x)|\leq k\quad(\mu\in\Omega,\ x\in D)
\]
hold if and only if \(\lambda(x)\leq k\) for every \(x\in D\).

If the union of the spectra of the actual imaginary differentials
along the prescribed compact rotations equals
\(\{\mu(x):\mu\in\Omega,\ x\in D\}\), the same equivalence
characterizes level at most \(k\) for \(k\geq0\). If the rotations
have period \(4\pi\), every \(\lambda(x)\) belongs to
\(\tfrac12\mathbb Z\).

**Proof.** The absolute-value bounds imply the inequalities for
\(\lambda\), since \(\lambda\) is a weight. Conversely, choose a
dominant \(y\) for a tested direction \(x\). If
\(\mu(x)=\nu(y)\), then \((\lambda-\nu)(y)\geq0\), and hence
\(\mu(x)\leq\lambda(y)\leq k\). Applying the same argument to \(-x\)
gives the opposite bound. Under the spectral comparison these are
exactly the inequalities defining the level. Since \(\lambda\in\Omega\),
each \(\lambda(x)\) occurs in the spectrum, so the periodic spectrum
theorem gives half-integrality. \(\square\)

**Proposition.** Let \(H=\operatorname{diag}(1,-1)\), and let \(J=E_{12}-E_{21}\), where \(E_{ij}\) is the \((i,j)\)-matrix unit. In \(\operatorname{SL}_2(\mathbb C)\) there is an element conjugating \(H\) to \(iJ\). There is also such a conjugating element in \(\operatorname{U}(2)\).

**Proof.** The columns of the matrix
\[
P=\begin{pmatrix}1&-i/2\\-i&1/2\end{pmatrix}
\]
are eigenvectors of \(iJ\) with respective eigenvalues \(1\) and \(-1\), and \(\det P=1\). Multiplying the first column by \((1+i)/2\) and replacing the second column by \((1+i)(1,i)^{\mathsf T}/2\) gives orthonormal eigenvectors with the same eigenvalues. The resulting matrix is unitary. \(\square\)

**Proposition.** Let $K=MH$, where $M$ and $H$ are subgroups of $K$.
Let $V$ be an irreducible complex representation of $K$ and let
$0\ne W\subseteq V$ be an $H$-invariant subspace. Let $D\in
\operatorname{End}_{\mathbb C}(V)$ preserve $W$ and suppose that
$D|_W$ is diagonalizable. Suppose every $m\in M$ conjugates $D$ to
$D$ or to $-D$. For every $c\in\mathbb R$, all eigenvalues of $D$
have absolute value at most $c$ if and only if all eigenvalues of
$D|_W$ have absolute value at most $c$.

**Proof.** Every eigenvector in $W$ is an eigenvector in $V$.
Conversely, suppose the bound holds on $W$. Let $P$ be the span in
$V$ of the eigenspaces of $D$ with eigenvalues of absolute value at
most $c$. Diagonalizability gives $W\subseteq P$, and the conjugation
hypothesis implies $mP\subseteq P$ for each $m\in M$. Since
$K=MH$, the span of the $K$-translates of $W$ is contained in $P$.
This span is nonzero and $K$-invariant, hence is $V$. The eigenspaces
of distinct eigenvalues are linearly independent, so $P=V$ excludes
any eigenvalue of absolute value greater than $c$. $\square$

**Corollary.** Let $\widetilde K$ be the covered compact subgroup of
the split group, and let $\mu$ be a smooth irreducible
finite-dimensional complex representation of $\widetilde K$. The
level defined by the original normalized compact root rotations can be
computed on any irreducible constituent of $\mu|_{\widetilde K^\circ}$.

**Proof.** Each normalized rotation lies in $\widetilde K^\circ$
because its curve starts at the identity. Differentiating the
equivariance identity along this curve identifies the operator on the
constituent with the restriction of the operator on $\mu$. The period
$4\pi$ gives diagonalizability. The compact component comparison gives
$\widetilde K=\widetilde M\widetilde K^\circ$, where $\widetilde M$
is the covered compact Cartan. Conjugation by $\widetilde M$ fixes
each normalized curve or reverses its parameter. On differentiation,
the corresponding imaginary operator is therefore preserved up to
sign. Apply the preceding proposition to each normalized root.
$\square$

**Proposition.** Let $(X,Y,H)$ be an $\mathfrak{sl}_2$-triple in a
complex Lie algebra $\mathfrak g$, with $[X,Y]=H$, $[H,X]=2X$, and
$[H,Y]=-2Y$. Suppose $\operatorname{ad}X$ and $\operatorname{ad}Y$
are nilpotent. There is a Lie algebra automorphism $c$ such that
$cH=i(X-Y)$ and $cX=X+iH+Y$. Moreover, $c$ fixes the common centralizer
of $X$ and $Y$ pointwise.

**Proof.** Put $c=\exp(-i\operatorname{ad}Y)\exp(-i\operatorname{ad}X/2)$.
Each finite exponential is a Lie algebra automorphism. On $H$ and
$X$, the exponential of $-i\operatorname{ad}X/2$ has values $H+iX$
and $X$, respectively. The exponential of $-i\operatorname{ad}Y$
has values $H-2iY$ and $X+iH+Y$, respectively. Applying the second
exponential to the first pair gives the two asserted images. Both
derivations vanish on the common centralizer. $\square$

**Corollary.** Let \((X_j,Y_j,H_j)\), for \(j\) in a finite index set,
be triples satisfying the preceding hypotheses. Suppose that any two
distinct triples generate commuting Lie subalgebras. There is an
automorphism with the preceding Cayley action on every triple,
fixing their common centralizer pointwise.

**Proof.** Compose the Cayley automorphisms for the individual
triples. Each automorphism fixes every other triple pointwise,
because it fixes the common centralizer of its two root vectors.
It fixes their linear span as well, so the composite has the
claimed action on each triple. \(\square\)

**Proposition.** Let \(\mathfrak g\) be a finite-dimensional real Lie
algebra with nondegenerate Killing form and split Cartan subalgebra
\(\mathfrak a\). Let \(\theta\) be a Cartan involution negating
\(\mathfrak a\). For a root \(\alpha\) of \(\mathfrak a\), choose an
\(\mathfrak{sl}_2\)-triple \((X,Y,H)\) with \(X\) and \(Y\) of weights
\(\alpha\) and \(-\alpha\), respectively, and with
\(\theta X=-Y\), \(\theta Y=-X\). Let \(c\) be the Cayley automorphism
of \(\mathfrak g_{\mathbb C}\) given by the rank-one proposition. Then
\(c(\mathfrak a_{\mathbb C})\) is a \(\theta_{\mathbb C}\)-stable
Cartan subalgebra. The root \(\beta=\alpha_{\mathbb C}\circ c^{-1}\)
is imaginary and noncompact. Its canonical coroot is
\(i(X-Y)\). Here an imaginary root is a root fixed by
\(\theta_{\mathbb C}\), and it is noncompact if the involution
acts by \(-1\) on its root space.

**Proof.** The matrix of the complex Killing form in a basis extended
from \(\mathfrak g\) is obtained from the real Killing matrix by scalar
extension. Thus its determinant is nonzero. The subalgebra
\(\mathfrak a_{\mathbb C}\) is nilpotent by scalar extension. If
\(u+iv\) normalizes it, then, on taking brackets with real Cartan
elements, both \(u\) and \(v\) normalize \(\mathfrak a\). Hence
\(u,v\in\mathfrak a\). It follows that \(\mathfrak a_{\mathbb C}\)
is a Cartan subalgebra. Bilinearity of the bracket identifies \(X\)
and \(Y\) as vectors in the opposite root spaces for the complex
extension \(\alpha_{\mathbb C}\). The triple identifies \(H\) as the
canonical coroot. Transport by \(c\) therefore identifies \(cH\) as
the coroot of \(\beta\).

Every vector of \(\mathfrak a_{\mathbb C}\) is of the form \(u+tH\)
with \(\alpha_{\mathbb C}(u)=0\). The automorphism \(c\) fixes \(u\),
so the transported vector is \(u+ti(X-Y)\).
The involution negates \(u\) and fixes \(i(X-Y)\). This proves
stability of the transported Cartan and shows that \(\beta\) is
imaginary, since it vanishes on the \(-1\)-eigenspace of the
involution there. Finally, the involution negates \(cX=X+iH+Y\).
The \(\beta\)-root space is one-dimensional and spanned by \(cX\),
so \(\beta\) is noncompact. \(\square\)

**Lemma.** Let \(\mathfrak g\) be a real Lie algebra and
\(W\subseteq\mathfrak g\) a real vector subspace. If
\(W_{\mathbb C}\) is a Cartan subalgebra of \(\mathfrak g_{\mathbb C}\),
then \(W\) is a Cartan subalgebra of \(\mathfrak g\).

**Proof.** For \(x,y\in W\), the bracket \([x,y]\) belongs to
\(W_{\mathbb C}\) and is real, so it belongs to \(W\). The lower
central series of \(W\) maps injectively into that of
\(W_{\mathbb C}\), hence \(W\) is nilpotent. If \(x\in\mathfrak g\)
normalizes \(W\), complex bilinearity shows that \(x\) normalizes
\(W_{\mathbb C}\). Consequently \(x\) belongs to \(W_{\mathbb C}\)
and hence to \(W\). This proves self-normalization. \(\square\)

**Proposition.** Let \(\mathfrak g\) be a finite-dimensional real
semisimple Lie algebra, \(\mathfrak a\) a split Cartan subalgebra,
and \(\theta\) a Cartan involution negating \(\mathfrak a\).
For each root \(\alpha\), choose an \(\mathfrak{sl}_2\)-triple
\((X_\alpha,Y_\alpha,H_\alpha)\) with \(X_\alpha\) and \(Y_\alpha\) in
the root spaces for \(\alpha\) and \(-\alpha\), respectively, and with
\(\theta X_\alpha=-Y_\alpha\), \(\theta Y_\alpha=-X_\alpha\).
Then \(H_\alpha\) is the canonical coroot of \(\alpha\).
Put \(Z_\alpha=X_\alpha-Y_\alpha\). For any finite
[[node:unitary_shimura.strongly_orthogonal_rotations|pairwise strongly orthogonal]]
set \(S\), put
\[
\mathfrak a_0=\bigcap_{\alpha\in S}\ker\alpha,\qquad
\mathfrak t_S=\operatorname{span}_{\mathbb R}\{Z_\alpha:\alpha\in S\}.
\]
Then \(\mathfrak h_S=\mathfrak a_0\oplus\mathfrak t_S\) is a
\(\theta\)-stable real Cartan subalgebra with fixed subalgebra
\(\mathfrak t_S\). Its complexification is the image of
\(\mathfrak a_{\mathbb C}\) under simultaneous Cayley conjugation.
One can choose \(S\) so that \(\mathfrak t_S\) is maximal abelian
in the fixed Lie algebra \(\mathfrak g^\theta\). For each root
\(\alpha\) in this choice of \(S\), its transported root in
\(\mathfrak h_{S,\mathbb C}\) is noncompact imaginary with coroot
\(iZ_\alpha\).

**Proof.** Strong orthogonality makes the rank-one subalgebras
commute. The root-string theorem gives
\(\alpha(H_\gamma)=0\) for distinct \(\alpha,\gamma\in S\), and
\(\alpha(H_\alpha)=2\). Thus every \(v\in\mathfrak a_{\mathbb C}\)
can be written as
\[
v=u+\sum_{\alpha\in S}\frac{\alpha(v)}2 H_\alpha,
\qquad u\in\mathfrak a_{0,\mathbb C}.
\]
The simultaneous automorphism \(c\) fixes \(\mathfrak a_{0,\mathbb C}\)
pointwise and sends \(H_\alpha\) to \(iZ_\alpha\). Hence
\(c(\mathfrak a_{\mathbb C})=(\mathfrak a_0+\mathfrak t_S)_{\mathbb C}\).
The preceding lemma proves that this real sum is a Cartan subalgebra.
The involution acts as \(-1\) on the first summand and \(1\) on the
second, which also proves that their intersection is zero.

Choose \(S\) by the
[[node:unitary_shimura.self_centralizing_compact_root_span|compact centralizer theorem]].
The centralizer of \(\mathfrak t_S\) in \(\mathfrak g^\theta\) is
\(\mathfrak t_S\) itself, so \(\mathfrak t_S\) is maximal abelian
there. The transported root is \(\beta=\alpha_{\mathbb C}\circ c^{-1}\)
and its canonical coroot is \(cH_\alpha=iZ_\alpha\).
Its root space is spanned by
\(cX_\alpha=X_\alpha+iH_\alpha+Y_\alpha\), which the involution
negates. Applying the involution to the root equation for
\(cX_\alpha\) shows that \(\beta\) is fixed as a functional, since
\(cX_\alpha\ne0\). This proves that \(\beta\) is noncompact imaginary.
\(\square\)



**Lemma.** Let \(\mathfrak b\) be a Cartan subalgebra of a finite-dimensional
complex semisimple Lie algebra \(\mathfrak l\), and let \(\beta\) have maximal
length among the roots of \((\mathfrak l,\mathfrak b)\) for a Weyl-invariant
positive form. The eigenspace of \(\operatorname{ad}(\beta^\vee)\) for
eigenvalue \(2\) is the \(\beta\)-root space.

**Proof.** The root space decomposition expresses this eigenspace as the
sum of the root spaces for roots \(\delta\) with
\(\delta(\beta^\vee)=2\). This equality excludes \(-\beta\). If
\(\delta\ne\beta\) as well, the root–coroot length bound implies that
\(\delta\) is longer than \(\beta\), a contradiction. Thus the eigenspace
is exactly the \(\beta\)-root space. \(\square\)

**Lemma.** Let \(\theta\) be an automorphism of a real Lie algebra
\(\mathfrak g\) and let \(u,v,Z\in\mathfrak g\) satisfy
\(\theta u=-u\) and \(\theta v=-v\). Suppose the elements
\(u+iv,u-iv,iZ\) form an \(\mathfrak{sl}_2\)-triple in
\(\mathfrak g_{\mathbb C}\), with diagonal member \(iZ\). There are
real vectors \(X,Y\) such that \(X,Y,2u\) form an
\(\mathfrak{sl}_2\)-triple with diagonal member \(2u\) and
\(\theta X=-Y\), \(X-Y=Z\).

**Proof.** Taking real and imaginary parts of the complex triple
relations gives \([u,v]=-Z/2\), \([Z,u]=2v\), and
\([Z,v]=-2u\). The first equality implies \(\theta Z=Z\).
Put \(X=-v+Z/2\) and \(Y=-v-Z/2\). The three bracket identities give
\([2u,X]=2X\), \([2u,Y]=-2Y\), and \([X,Y]=2u\).
If \(u=0\), then \([Z,u]=2v\) forces \(v=0\), contrary to the
nonzero upper vector \(u+iv\) of the complex triple. The asserted
involution and difference identities follow from the definitions
of \(X\) and \(Y\). \(\square\)

**Lemma.** Let \(H\) be an element of a real Lie algebra \(\mathfrak g\).
Suppose that \(H\) is conjugate by a complex Lie algebra automorphism of
\(\mathfrak g_{\mathbb C}\) to an element \(T\) whose adjoint eigenspace
for eigenvalue \(2\) is one-dimensional over \(\mathbb C\). If \(X\ne0\)
is a real eigenvector of \(\operatorname{ad}H\) for eigenvalue \(2\),
then every real vector in that eigenspace is a real multiple of \(X\).

**Proof.** The inverse conjugation carries the complexifications of
\(X\) and any such vector \(Y\) into the eigenspace of
\(\operatorname{ad}T\). Since the image of \(X\) is nonzero, the two
images are proportional over \(\mathbb C\). Applying the conjugation
gives \(Y=cX\) in the complexification for some \(c\in\mathbb C\).
Taking real parts gives \(Y=(\operatorname{Re}c)X\). \(\square\)

**Lemma.** Let \(\mathfrak b\) be a real Cartan subalgebra of a
finite-dimensional real semisimple Lie algebra, and let \(\beta\) be a
root of \(\mathfrak b_{\mathbb C}\) whose restriction to \(\mathfrak b\)
is purely imaginary. If \(u+iv\) belongs to the \(\beta\)-root space,
where \(u\) and \(v\) are real, then \(u-iv\) belongs to the
\((-\beta)\)-root space.

**Proof.** For \(t\in\mathfrak b\), write \(\beta(t)=iq\) with
\(q\in\mathbb R\). The real and imaginary parts of the root equation
give \([t,u]=-qv\) and \([t,v]=qu\). Thus
\([t,u-iv]=-iq(u-iv)\) for every \(t\in\mathfrak b\). Complex linearity
extends this identity to \(\mathfrak b_{\mathbb C}\). \(\square\)

**Lemma.** Let \(\theta\) be a Cartan involution of a finite-dimensional
real semisimple Lie algebra \(\mathfrak g\), and let \(\beta\) be a
root of the complexification of a real Cartan subalgebra
\(\mathfrak b\). Suppose that \(\theta\) acts by \(-1\) on the
\(\beta\)-root space. There are real vectors \(u,v,Z\) such that
\(\theta u=-u\), \(\theta v=-v\), and \(u+iv,u-iv,iZ\) form an
\(\mathfrak{sl}_2\)-triple with diagonal member \(iZ=\beta^\vee\).
The two root vectors belong to the \(\beta\) and \(-\beta\) root
spaces, respectively.

**Proof.** Choose a nonzero vector \(E=u+iv\) in the \(\beta\)-root
space and write \(B\) for the Killing form, extended complex
bilinearly when necessary. Since \(\theta E=-E\), the real vectors
\(u,v\) lie in the \(-1\) eigenspace of \(\theta\), and
\(S=B(u,u)+B(v,v)>0\). For \(t\in\mathfrak b\) write
\(\beta(t)=a+ib\) with \(a,b\in\mathbb R\). The root equation gives
\([t,u]=au-bv\) and \([t,v]=bu+av\). Invariance gives
\(B([t,u],u)=B([t,v],v)=0\). Adding these two identities gives
\(aS=0\), so \(a=0\). By the preceding lemma,
\(F=u-iv\) lies in the \((-\beta)\)-root space.

The root-space bracket formula gives
\(D=[E,F]\in\mathbb C\beta^\vee\) and \(D\ne0\), since \(B(E,F)=S>0\).
The bracket also gives \(D=iZ_0\), where \(Z_0=[v,u]-[u,v]\) is fixed
by \(\theta\). Thus \(B(D,D)=-B(Z_0,Z_0)>0\). Invariance yields
\(B(D,D)=\beta(D)S\). It follows that \(q=\beta(D)>0\). Multiplying
both \(E\) and \(F\) by the positive real number \(\sqrt{2/q}\)
produces a conjugate pair whose bracket has \(\beta\)-value \(2\).
This bracket is \(\beta^\vee\), and the two root equations give
the remaining triple identities. \(\square\)

**Corollary.** If \(\beta\) in the lemma has maximal root length,
there is a real \(\mathfrak{sl}_2\)-triple \((H,X,Y)\) with
\(\theta H=-H\), \(\theta X=-Y\), and \(i(X-Y)=\beta^\vee\).
The adjoint eigenspace of \(H\) for eigenvalue \(2\) is
\(\mathbb R X\).

**Proof.** Apply the real rank-one construction above to the
normalized conjugate pair \(E=u+iv\), \(F=u-iv\). The resulting
diagonal is \(H=2u\). Cayley conjugation for the complex triple with
root vectors \(-iE,iF\) carries \(\beta^\vee\) to \(E+F=H\).
The maximal-length eigenspace lemma and the root-space dimension
theorem give a one-dimensional complex eigenspace for eigenvalue
\(2\) at \(\beta^\vee\). The real descent lemma gives the asserted
real eigenspace at \(H\). \(\square\)

**Proposition.** Let \(\mathfrak a\) be a split Cartan subalgebra of
a finite-dimensional real semisimple Lie algebra \(\mathfrak g\).
For any complex Lie algebra automorphism \(c\) of
\(\mathfrak g_{\mathbb C}\), complexification and transport by \(c\)
give a bijection from the roots of \(\mathfrak a\) to the roots of
\(c(\mathfrak a_{\mathbb C})\). The bijection preserves the integral
Cartan pairings and the canonical squared root lengths.

**Proof.** Each real split root has a real rank-one triple.
Complexifying and applying \(c\) transport its root functional and
canonical coroot together. Conversely, a root of
\(c(\mathfrak a_{\mathbb C})\) pulls back to the complex extension of a
real split root. Restriction to \(\mathfrak a\) determines this root
uniquely, and complex linearity determines its transported functional.
Thus the correspondence is bijective. Evaluating a root functional on
a coroot shows that it preserves the integral Cartan pairings.
For the canonical form, the squared length of a root \(\alpha\) is
\(\sum_\gamma\langle\alpha,\gamma^\vee\rangle^2\), summed over all
roots \(\gamma\). Reindexing this sum proves preservation of length.
\(\square\)

**Lemma.** Let \(\theta\) be a Cartan involution of a finite-dimensional
real semisimple Lie algebra \(\mathfrak g\) and let \(\mathfrak b\) be
a real Cartan subalgebra. Suppose that
\(\mathfrak t=\mathfrak b\cap\mathfrak g^\theta\) is its own
centralizer in \(\mathfrak g^\theta\). Then the centralizer of
\(\mathfrak t\) in \(\mathfrak g\) is \(\mathfrak b\).

**Proof.** Let \(\mathfrak z\) be the centralizer of \(\mathfrak t\)
in \(\mathfrak g\). Since \(\theta\) fixes \(\mathfrak t\) pointwise,
the subalgebra \(\mathfrak z\) is \(\theta\)-stable and its fixed part
is \(\mathfrak t\). If \(u,v\) are in the \(-1\) eigenspace of
\(\theta\) in \(\mathfrak z\), then \([u,v]\in\mathfrak t\). For the
Killing form \(B\), invariance gives
\[
B([u,v],[u,v])=B(u,[v,[u,v]])=0.
\]
Negative definiteness on \(\mathfrak g^\theta\) gives \([u,v]=0\).
The fixed part \(\mathfrak t\) commutes with all of \(\mathfrak z\)
by definition. Thus \(\mathfrak z\) is abelian. It contains
\(\mathfrak b\) and normalizes it, so self-normalization of the Cartan
gives \(\mathfrak z=\mathfrak b\). \(\square\)

**Corollary.** One can prescribe a split root of maximal squared length
in the construction of a fundamental Cartan by simultaneous Cayley
conjugation. The transported root is a noncompact imaginary root of
maximal squared length and its coroot is the imaginary multiple of the
prescribed split compact generator.

**Proof.** Begin the strongly orthogonal construction with the prescribed
root and apply simultaneous Cayley conjugation to the resulting family.
The coroot formula holds for each member of the family, and the root
correspondence preserves the canonical squared lengths. \(\square\)

**Corollary.** In a faithful inverse-transpose realization with compact
fixed subgroup and semisimple real Lie algebra, each maximal-length
noncompact imaginary coroot is conjugate by the compact identity
component to the imaginary multiple of a prescribed split compact
generator, up to sign.

**Proof.** Take the real rank-one triple constructed from the imaginary
coroot. Conjugate the diagonal member into the split Cartan by the compact
identity component. Conjugation preserves both its two-eigenspace and the
relation between the upper and lower vectors under the Cartan involution.
The two-eigenspace is one-dimensional, so the conjugated upper vector
belongs to a single split root space. Sign uniqueness of the normalized
split triple gives the asserted conjugacy. \(\square\)

**Lemma.** Suppose the largest squared root length of a finite irreducible
reduced crystallographic root system is twice the squared length of
\(\alpha\). Then \(2\alpha=u-v\) for strongly orthogonal roots \(u,v\)
of maximal squared length.

**Proof.** The roots of maximal length span the root space, so some
maximal-length root is nonorthogonal to \(\alpha\). Choose its sign so
that it has positive pairing with \(\alpha\) and denote it by \(u\).
The squared-length ratio, integrality of the Cartan pairings, and the
strict Cauchy–Schwarz inequality give
\(\langle\alpha,u^\vee\rangle=1\) and
\(\langle u,\alpha^\vee\rangle=2\). Thus
\(v=s_\alpha(u)=u-2\alpha\) has the same length as \(u\) and is
orthogonal to \(u\). The squared lengths of \(u\pm v\) exceed the
maximum, so \(u,v\) are strongly orthogonal. \(\square\)

**Lemma.** In a split simple real Lie algebra of type other than \(G_2\),
suppose the roots \(\gamma,\alpha,u=\gamma+\alpha\) satisfy
\(u(\gamma^\vee)=u(\alpha^\vee)=2\) and
\(\alpha(u^\vee)=1\). Write \((e,f)\), \((x,y)\), and \((z,w)\)
for their normalized upper and lower root vectors, respectively. Then
\([f,z]=r x\) and \([e,x]=2r z\) for some \(r\in\{1,-1\}\).

**Proof.** The bracket \([e,z]\) is zero because its weight would
take the value \(4\) on \(\gamma^\vee\). Since the
\(\alpha\)-root space is one-dimensional, \([f,z]=r x\) for
some real \(r\). The Jacobi identity gives \(r[e,x]=2z\).
Applying the Cartan involution gives \(r[y,f]=2w\).
The Killing form \(B\) satisfies
\[
B(x,y)=B(\alpha^\vee,u^\vee)=2B(z,w),\qquad
rB(x,y)=B(z,[y,f]).
\]
The first identity uses the two given Cartan pairings and the second
uses invariance. Thus \(2r^2 B(z,w)=2B(z,w)\). The value
\(B(z,w)=-B(z,\theta z)\) is positive, hence \(r^2=1\).
Substitution yields \([e,x]=2r z\). \(\square\)

The spectral comparison also applies when the weight evaluations are
the union of the differential spectra and their negatives. Taking
absolute values gives the same bounds, and negation preserves
\(\tfrac12\mathbb Z\).

**Proposition.** In the preceding faithful realization, suppose
\(\mathfrak b_1,\mathfrak b_2\) are real Cartans and each
\(\mathfrak b_j\cap\mathfrak g^\theta\) is its own centralizer in
\(\mathfrak g^\theta\). An element of the compact identity component
conjugates \(\mathfrak b_1\) to \(\mathfrak b_2\).

**Proof.** Write \(\mathfrak t_j=\mathfrak b_j\cap\mathfrak g^\theta\).
Choose \(T_j\in\mathfrak t_j\) with centralizer \(\mathfrak t_j\) in
\(\mathfrak g^\theta\). Such an element exists by simultaneously
diagonalizing the commuting skew-adjoint maps \(\operatorname{ad}H\),
\(H\in\mathfrak t_j\), with respect to the negative Killing form on
\(\mathfrak g^\theta\), and avoiding the kernels of their nonzero joint
weights. The function \(k\mapsto -B(T_2,\operatorname{Ad}(k)T_1)\)
attains a maximum on the compact identity component. Differentiating
along every one-parameter subgroup and using invariance of \(B\) shows
that \([T_2,\operatorname{Ad}(k)T_1]=0\) there. Thus
\(\operatorname{Ad}(k)T_1\in\mathfrak t_2\), and
\(\mathfrak t_2\subseteq\operatorname{Ad}(k)\mathfrak t_1\).
The latter subalgebra is abelian, so self-centralization of
\(\mathfrak t_2\) gives equality. Taking centralizers in
\(\mathfrak g\) gives
\(\operatorname{Ad}(k)\mathfrak b_1=\mathfrak b_2\). \(\square\)

**Corollary.** Suppose \(\gamma,\alpha\) are orthogonal short roots and
\(u=\gamma+\alpha\), \(v=\alpha-\gamma\) are long roots of squared
length twice that of \(\alpha\). Let \(Z_j\) be the prescribed
compact generator for \(j\). There are signs \(r,s\in\{1,-1\}\) for
which
\[
[Z_\gamma,Z_\alpha]=2r Z_u-2s Z_v,\qquad
[Z_\gamma,[Z_\gamma,Z_\alpha]]=-4 Z_\alpha.
\]

**Proof.** The length and orthogonality conditions give the Cartan
pairings in the three-term string lemma. Apply it to \(\gamma,\alpha,u\)
and to \(-\gamma,\alpha,v\), using the swapped upper and lower
vectors of \(\gamma\) for \(-\gamma\). Write \(e,f\) for the
upper and lower vectors of \(\gamma\), and \(x\) for the upper
vector of \(\alpha\). The two formulas for \([e,x]\) and \([f,x]\)
give the first identity upon adding its Cartan-involution image.
The brackets of \(e\) with the upper vector of \(u\), and of
\(f\) with the upper vector of \(v\), vanish by the Cartan integer
bound. The two reverse brackets then give
\([e-f,[e-f,x]]=-(2r^2+2s^2)x=-4x\). The compact generator
\(e-f\) is fixed by the involution. Adding the involution image again
gives the second identity. \(\square\)

Interchanging \(\gamma\) and \(\alpha\) and replacing \(v\) by \(-v\)
in the same corollary gives
\[
[Z_\alpha,[Z_\alpha,Z_\gamma]]=-4Z_\gamma.
\]
Indeed, evaluating \(u=\gamma+\alpha\) on \(u^\vee\) gives
\(\langle\gamma,u^\vee\rangle=1\), and evaluating
\(v=-\gamma+\alpha\) on \(v^\vee\) gives
\(\langle\gamma,v^\vee\rangle=-1\). Since
\((-v)^\vee=-v^\vee\), these are precisely the remaining Cartan
pairings required after the interchange. The normalized generators
remain those prescribed at each root.

**Corollary.** In a faithful smooth realization, let \(Z\) be fixed
by the differential of the involution and suppose that
\([Z,[Z,X]]=-4X\). The element \(\exp(\pi Z/4)\) belongs to the compact
identity component and carries \(X\) to \(\tfrac12[Z,X]\) by the adjoint
action.

**Proof.** The path \(t\mapsto\exp(tZ)\) is fixed by the involution
and starts at the identity. The square of \(\operatorname{ad}(Z/2)\)
acts as \(-1\) on the invariant real span of \(X\) and \([Z,X]\).
At angle \(\pi/2\), the exponential on that span is
\(\operatorname{ad}(Z/2)\). \(\square\)

**Corollary.** In a faithful smooth realization with compact fixed
subgroup and semisimple real Lie algebra, let \(\mathfrak b\) be a
prescribed fundamental Cartan. If \(\alpha\) is a split root of maximal
squared length, the imaginary multiple of its prescribed compact
generator is conjugate under the compact identity component to a
noncompact imaginary coroot of maximal squared length at \(\mathfrak b\).

**Proof.** Construct a fundamental Cartan by simultaneous Cayley
conjugation using a strongly orthogonal family containing \(\alpha\).
Conjugate this Cartan to \(\mathfrak b\) by an element of the compact
identity component. The resulting complex automorphism commutes with the
Cartan involution and carries the first Cartan's root spaces and coroots
to those of \(\mathfrak b\). It therefore preserves imaginary
noncompactness. The canonical squared root lengths are preserved by
reindexing the sum of the squared Cartan pairings. \(\square\)

**Lemma.** Let \(B\) be the Killing form of a complex semisimple Lie
algebra \(\mathfrak g\), let \(\mathfrak b\) be a Cartan subalgebra,
and let \(\theta\) be an involution of \(\mathfrak g\). Suppose that
\(x\ne0\) is fixed by \(\theta\), that \([H,x]=rx\) for
\(H\in\mathfrak b\) and \(r\ne0\), and that \(x\) centralizes a
subspace \(U\subseteq\mathfrak b\). There is a root \(\beta\) of
\(\mathfrak b\) with \(\beta(H)=-r\) and \(\beta|_U=0\) whose
root space contains a vector \(y\) with \(\theta y\ne-y\).

**Proof.** Nondegeneracy of \(B\) and the Cartan weight decomposition
give a weight vector \(y\) of weight \(\beta\) such that
\(B(x,y)\ne0\). For \(H'\in\mathfrak b\) with \([H',x]=r'x\),
invariance gives \((r'+\beta(H'))B(x,y)=0\). Apply this identity to
\(H\) and to the elements of \(U\). Since \(r\ne0\), the weight
\(\beta\) is a root. If \(\theta y=-y\), invariance under
\(\theta\) would give \(B(x,y)=-B(x,y)\), a contradiction.
\(\square\)

**Lemma.** Let \(u,v,\alpha\) be roots with \(u+v=2\alpha\),
\(\langle u,\alpha^\vee\rangle=2\), and
\(\langle\alpha,u^\vee\rangle=1\). Then
\(\alpha^\vee=u^\vee+v^\vee\).

**Proof.** The root reflection \(s_\alpha\) sends \(u\) to
\(u-2\alpha=-v\). The corresponding action on coroots sends
\(u^\vee\) to \(u^\vee-\alpha^\vee\). Hence
\(u^\vee-\alpha^\vee=-v^\vee\), which gives the identity.
\(\square\)

**Corollary.** In the rank-two situation above, a quarter-angle compact
rotation carries the prescribed short-root generator to
\(rZ_u-sZ_v\), where \(r,s\in\{1,-1\}\). This follows by applying
the adjoint exponential formula to the normalized bracket identity.

**Lemma.** Suppose \(u,v\) are orthogonal long roots and
\(\alpha=(u+v)/2\) is a short root with coroot
\(\alpha^\vee=u^\vee+v^\vee\). If \(\delta\) is a root in their
plane with \(\langle\delta,\alpha^\vee\rangle=2\), and both
\(\langle\delta,u^\vee\rangle\) and \(\langle\delta,v^\vee\rangle\)
are at most \(2\), then \(\delta\in\{u,\alpha,v\}\).

**Proof.** The two integral pairings add to \(2\) and each is at
most \(2\). The ordered pair is therefore one of \((2,0)\),
\((1,1)\), and \((0,2)\). Orthogonality implies that these two
pairings determine the root in the plane, giving the three asserted
possibilities. \(\square\)

If an imaginary root space contains a vector \(y\) with
\(\theta y\ne-y\), then \(y+\theta y\) is a nonzero fixed vector in
that root space. Since the root space is one-dimensional, the root is
compact.

**Lemma.** Let \(\mathfrak g\) be a real Lie algebra, and let
\(\theta\) be a Lie algebra automorphism. Suppose that \(A,B\in\mathfrak g\)
are fixed by \(\theta\), that \(A\ne0\), and that
\[
[A,[A,B]]=-4B,\qquad [B,[B,A]]=-4A.
\]
Put \(D=\tfrac12[A,B]\). In \(\mathfrak g_{\mathbb C}\), the vector
\(x=1\otimes A-i\otimes B\) is nonzero, is fixed by the complexification
of \(\theta\), and satisfies \([i\otimes D,x]=-2x\). Every element
centralizing both \(1\otimes A\) and \(1\otimes B\) centralizes \(x\).

**Proof.** Antisymmetry gives \([D,A]=2B\) and \([D,B]=-2A\).
Complex bilinearity therefore gives
\[
[i\otimes D,x]=2i\otimes B-2\otimes A=-2x.
\]
The real part of \(x\) is \(A\), so \(x\ne0\). The two remaining
assertions follow from complex linearity. \(\square\)

**Corollary.** For the prescribed normalized generators in the short-root
plane above, there are signs \(r,s\in\{1,-1\}\) and a nonzero fixed
vector \(x\in\mathfrak g_{\mathbb C}\) such that
\[
[i\otimes(rZ_u-sZ_v),x]=-2x.
\]
Every element centralizing \(1\otimes Z_\gamma\) and
\(1\otimes Z_\alpha\) centralizes \(x\).

**Proof.** Apply the preceding lemma with \(A=Z_\gamma\) and
\(B=Z_\alpha\). Both double-bracket identities were proved above,
and \(\tfrac12[Z_\gamma,Z_\alpha]=rZ_u-sZ_v\). The normalized
rank-one homomorphism is injective, so \(Z_\gamma\ne0\).
The normalized compact generators are fixed by \(\theta\).
All hypotheses of the lemma therefore hold. \(\square\)

**Lemma.** Let \(\mathfrak b\) be a Cartan subalgebra of a complex
semisimple Lie algebra, and let \(\theta\) be an involution. Suppose
that \(u,v,\beta\) are roots satisfying
\[
\langle u,v^\vee\rangle=\langle v,u^\vee\rangle=0,\qquad
u+v=2\beta,\qquad \beta^\vee=u^\vee+v^\vee.
\]
Suppose that every root \(\delta\) satisfies
\(\langle\delta,u^\vee\rangle\leq2\) and
\(\langle\delta,v^\vee\rangle\leq2\). Suppose also that \(\beta\)
is imaginary and that \(\theta\) acts as \(-1\) on the \(u\)- and
\(v\)-root spaces. If a nonzero fixed vector \(x\) satisfies
\[
[\beta^\vee,x]=-2x,\qquad
[H,x]=0\quad(H\in\ker u\cap\ker v),
\]
then \(\beta\) is compact.

**Proof.** The Killing-form lemma gives a root \(\delta\) satisfying
\(\langle\delta,\beta^\vee\rangle=2\), vanishing on
\(\ker u\cap\ker v\), and admitting a root vector \(y\) with
\(\theta y\ne-y\). For every \(H\in\mathfrak b\), the element
\[
H-\tfrac12u(H)u^\vee-\tfrac12v(H)v^\vee
\]
belongs to \(\ker u\cap\ker v\). Evaluating \(\delta\) gives
\[
\delta=\tfrac12\langle\delta,u^\vee\rangle u+
\tfrac12\langle\delta,v^\vee\rangle v.
\]
The preceding root-plane lemma implies \(\delta\in\{u,\beta,v\}\).
The action of \(\theta\) excludes \(u\) and \(v\). Thus
\(\delta=\beta\), and the one-dimensional imaginary root space of
\(\beta\) contains a nonzero fixed vector. The root \(\beta\) is
therefore compact. \(\square\)

**Lemma.** Let \(S\) be a finite strongly orthogonal family of roots
of a real split Cartan \(\mathfrak a\), let \(u,v\in S\) be distinct,
and let \(c\) be a complex Lie algebra automorphism. Put
\(\mathfrak b=c(\mathfrak a_{\mathbb C})\), and denote by \(p,q\)
the complex linear functionals on \(\mathfrak b\) whose pullbacks by
\(c\) are the complexifications of \(u,v\), respectively. Suppose
that \(x\in\mathfrak g_{\mathbb C}\) centralizes
\(c(\bigcap_{j\in S}\ker j)\) and every \(c(j^\vee)\) with
\(j\in S\setminus\{u,v\}\). Then \(x\) centralizes
\(\ker p\cap\ker q\).

**Proof.** Strong orthogonality gives
\(i(j^\vee)=2\) for \(i=j\) and \(i(j^\vee)=0\) for distinct
\(i,j\in S\). Consequently every \(H\in\mathfrak a\) has the
decomposition
\[
H=H_0+\sum_{j\in S}\tfrac12j(H)j^\vee,\qquad
H_0\in\bigcap_{j\in S}\ker j.
\]
The same decomposition holds over \(\mathbb C\). If
\(p(cH)=q(cH)=0\), the summands indexed by \(u,v\) vanish.
Every remaining summand centralizes \(x\) by hypothesis.
Thus \([cH,x]=0\), as asserted. \(\square\)

**Corollary.** Let \(\mathfrak a\) be a real split Cartan of a real
semisimple Lie algebra with Cartan involution \(\theta\). Let
\(S\) be a strongly orthogonal family of roots of maximal squared
length, and let \(u,v\in S\). If a root \(\chi\) belongs to the
real span of \(u,v\), then its prescribed normalized compact generator
\(Z_\chi\) centralizes \(\bigcap_{j\in S}\ker j\) and commutes
with \(Z_j\) for every \(j\in S\setminus\{u,v\}\).

**Proof.** The root \(\chi\) vanishes on the common kernel. The root
equations for the upper and lower normalized vectors therefore show
that \(Z_\chi\) centralizes that kernel. If
\(j\in S\setminus\{u,v\}\), strong orthogonality gives
\(\langle u,j^\vee\rangle=\langle v,j^\vee\rangle=0\), hence
\(\langle\chi,j^\vee\rangle=0\). Since \(j\) has maximal squared
length, \(j\) and \(\chi\) are strongly orthogonal. The brackets
between their positive and negative root spaces vanish. Expanding
\(Z_j\) and \(Z_\chi\) as differences of normalized root vectors
gives \([Z_j,Z_\chi]=0\). \(\square\)

**Corollary.** Let \(\mathfrak g\) be a split real semisimple Lie
algebra whose root system is irreducible and not of type \(G_2\), and let
\(\theta\) be its Cartan involution. Fix a split Cartan
\(\mathfrak a\) negated by \(\theta\), with the prescribed normalized
root generators \(Z_j\). Suppose that \(\gamma,\alpha\) are
orthogonal short roots and that
\(u=\gamma+\alpha\), \(v=\alpha-\gamma\) have squared length twice
that of \(\alpha\). Let \(S\) be a strongly orthogonal family of
roots of maximal squared length containing \(u,v\), and let \(c\)
be the simultaneous Cayley transform at \(S\). Put
\(\mathfrak b=c(\mathfrak a_{\mathbb C})\) and
\(p=u_{\mathbb C}\circ c^{-1}\), \(q=v_{\mathbb C}\circ c^{-1}\).
There are signs \(r,s\in\{1,-1\}\) and a nonzero vector
\(x\in\mathfrak g_{\mathbb C}\), fixed by \(\theta\), such that
\[
[i\otimes(rZ_u-sZ_v),x]=-2x,\qquad
[H,x]=0\quad(H\in\ker p\cap\ker q).
\]

**Proof.** The normalized bracket identities give the fixed vector
\(x\) with the asserted eigenvalue. Both
\(\gamma=(u-v)/2\) and \(\alpha=(u+v)/2\) belong to the plane of
\(u,v\). By the preceding corollary, \(Z_\gamma\) and
\(Z_\alpha\) centralize the common root kernel and all remaining
selected generators. The simultaneous Cayley transform fixes that
kernel and sends \(j^\vee\) to \(iZ_j\) for every \(j\in S\).
The common-kernel lemma therefore shows that
\(1\otimes Z_\gamma\) and \(1\otimes Z_\alpha\) centralize
\(\ker p\cap\ker q\). The same is true of \(x\) by its
construction. \(\square\)

**Lemma.** Let \(\gamma,\alpha,u,v\) be roots satisfying
\[
u=\gamma+\alpha,\qquad v=-\gamma+\alpha,\qquad
\langle u,\gamma^\vee\rangle=\langle u,\alpha^\vee\rangle=2,
\qquad \langle\alpha,u^\vee\rangle=1.
\]
Then
\[
\alpha^\vee=u^\vee+v^\vee,\qquad
\gamma^\vee=u^\vee-v^\vee.
\]
For every \(r,s\in\{1,-1\}\), there is a root
\(\delta\in\{\alpha,-\alpha,\gamma,-\gamma\}\) satisfying
\[
\delta=\tfrac12(ru-sv),\qquad
\delta^\vee=ru^\vee-sv^\vee.
\]

**Proof.** The first coroot identity follows from
\(u+v=2\alpha\) and the half-sum coroot lemma.
Evaluating \(u=\gamma+\alpha\) on \(u^\vee\) gives
\(\langle\gamma,u^\vee\rangle=1\). Applying the same lemma to
\(u+(-v)=2\gamma\) gives the second coroot identity. For the ordered
sign pairs \((r,s)=(1,1),(1,-1),(-1,1),(-1,-1)\), choose
\(\delta=\gamma,\alpha,-\alpha,-\gamma\), respectively.
The displayed identities give the required roots and coroots.
\(\square\)

**Lemma.** Let \(\mathfrak b\) be a Cartan subalgebra of a complex
semisimple Lie algebra, let \(\theta\) be an involution preserving
\(\mathfrak b\), and let \(\beta\) be imaginary. If \(\theta\)
acts as \(-1\) on the \(\beta\)-root space, then \(\theta\) acts
as \(-1\) on the \((-\beta)\)-root space.

**Proof.** Choose a normalized root triple \(H,e,f\) for \(\beta\).
The relation \([e,f]=H\ne0\) and the Killing-form bracket formula
imply \(B(e,f)\ne0\). Suppose that a vector \(y\) in the
\((-\beta)\)-root space satisfies \(\theta y\ne-y\).
The root \(-\beta\) is imaginary, so the earlier compactness lemma
implies \(\theta f=f\). Invariance of the Killing form gives
\[
B(e,f)=B(\theta e,\theta f)=B(-e,f)=-B(e,f),
\]
contrary to \(B(e,f)\ne0\). \(\square\)

**Lemma.** Let \(\mathfrak b\) be a Cartan subalgebra of a complex
semisimple Lie algebra \(\mathfrak g\), let \(\beta\) be a root, and
let \(\chi\in\mathfrak b^*\). If \(\chi(\beta^\vee)=4\), then the
\(\chi\)-root space is zero.

**Proof.** If the \(\chi\)-root space contains a nonzero vector, then
\(\chi\ne0\), so \(\chi\) is a root. In a reduced crystallographic
root system, the Cartan integers belong to
\(\{-3,-2,-1,0,1,2,3\}\). Thus
\(\langle\chi,\beta^\vee\rangle\ne4\), a contradiction.
\(\square\)

**Lemma.** Let \(\theta\) be an involution preserving a Cartan subalgebra
\(\mathfrak b\) of a complex semisimple Lie algebra. The opposite of a
compact imaginary root is compact imaginary.

**Proof.** Let \(\beta\) be compact imaginary, and choose a normalized
root triple \(H,e,f\) for \(\beta\). As in the preceding opposite-root
lemma, \(B(e,f)\ne0\). If \(\theta f=-f\), then
\[
B(e,f)=B(\theta e,\theta f)=B(e,-f)=-B(e,f),
\]
a contradiction. The root \(-\beta\) is imaginary, and its root space
contains the vector \(f\) with \(\theta f\ne-f\). The compactness
criterion therefore proves that \(-\beta\) is compact.
\(\square\)

**Lemma.** Let \(\theta\) be an involution preserving a Cartan subalgebra
\(\mathfrak b\) of a complex semisimple Lie algebra. Let
\(\beta,\gamma,u\) be roots such that
\[
u=\beta+\gamma,\qquad \langle u,\beta^\vee\rangle=2.
\]
If \(\beta\) is compact imaginary and \(u\) is noncompact imaginary,
then \(\gamma\) is noncompact imaginary.

**Proof.** Choose a normalized root triple
\((\beta^\vee,e,f)\) for \(\beta\), and choose a nonzero vector
\(y\) in the \(u\)-root space. Both \(e\) and \(f\) are fixed
by \(\theta\), by the preceding lemma. The vector \([e,y]\) belongs
to the \((\beta+u)\)-root space. Since
\((\beta+u)(\beta^\vee)=4\), the first lemma gives \([e,y]=0\).
Put \(w=[f,y]\). Then \(w\) belongs to the \(\gamma\)-root space,
and the Jacobi identity gives
\[
[e,w]=[[e,f],y]+[f,[e,y]]=[\beta^\vee,y]=2y\ne0.
\]
Thus \(w\ne0\). Moreover,
\[
\theta w=[\theta f,\theta y]=[f,-y]=-w.
\]
The negative-eigenvector criterion proves that \(\gamma\) is
noncompact imaginary. \(\square\)

**Lemma.** Let \(R\) be a finite crystallographic root system in a
Euclidean space, and write \(\ell(\eta)=(\eta,\eta)\) for its squared
root length. Let \(u,v\in R\) be orthogonal, and let \(\delta\in R\)
belong to their span. If
\[
\ell(u)=\ell(v)=2\ell(\delta),
\]
then there are \(r,s\in\{1,-1\}\) such that
\[
\delta=\tfrac12(ru+sv).
\]

**Proof.** Put \(m=\langle\delta,u^\vee\rangle\) and
\(n=\langle\delta,v^\vee\rangle\). Orthogonality and the span
assumption give \(\delta=(mu+nv)/2\). The Cauchy--Schwarz inequality
and the squared-length ratio give \(m^2,n^2\leq2\). Integrality
therefore gives \(m,n\in\{-1,0,1\}\). The squared-length identity gives
\[
2=m^2+n^2.
\]
Consequently \(m,n\in\{1,-1\}\), as required. \(\square\)

**Proposition.** Let \(\theta\) be an involution preserving a Cartan
subalgebra \(\mathfrak b\) of a complex semisimple Lie algebra, and let
\(\ell\) be squared root length for a positive invariant form. Suppose
that \(\beta,u,v\) are roots satisfying
\[
(u,v)=0,\qquad u+v=2\beta,\qquad
\ell(u)=\ell(v)=2\ell(\beta).
\]
Suppose that \(\beta\) is compact imaginary and \(u\) is noncompact
imaginary. For every compact imaginary root \(\delta\) in the span of
\(u,v\) with \(\ell(\delta)=\ell(\beta)\), one has
\[
\delta^\vee=\beta^\vee\quad\text{or}\quad
\delta^\vee=-\beta^\vee.
\]

**Proof.** Orthogonality gives
\(\langle\beta,u^\vee\rangle=
\langle\beta,v^\vee\rangle=1\). The root-length ratio therefore gives
\(\langle u,\beta^\vee\rangle=2\). Let
\(\gamma=s_v\beta=\beta-v=(u-v)/2\), where \(s_v\) denotes reflection
in \(v\). Then \(u=\beta+\gamma\), so the preceding root-space lemma
proves that \(\gamma\) and \(-\gamma\) are noncompact imaginary.
By the preceding squared-length lemma,
\(\delta\in\{\beta,-\beta,\gamma,-\gamma\}\). Compactness excludes
the last two possibilities. The coroots of opposite roots are opposite,
which proves the assertion. \(\square\)

**Corollary.** Let \(R\) be the root system of a split Cartan subalgebra
of a finite-dimensional real semisimple Lie algebra, and let \(\ell\)
denote squared root length for a positive invariant form. Let
\(S\subseteq R\) be finite and \(\alpha\in R\). Suppose that
\[
\ell(j)=2\ell(\alpha)\quad(j\in S),\qquad
\alpha=\sum_{j\in S}\frac{\langle\alpha,j^\vee\rangle}{2}j.
\]
Then there are distinct roots \(u,v\in S\) and signs
\(r,s\in\{1,-1\}\) such that
\[
\alpha=\tfrac12(ru+sv).
\]

**Proof.** Put \(m_j=\langle\alpha,j^\vee\rangle\) for \(j\in S\).
The squared-length ratio gives
\(\langle j,\alpha^\vee\rangle=2m_j\). Evaluating the assumed
expansion on \(\alpha^\vee\) therefore gives
\[
2=\sum_{j\in S}m_j^2.
\]
The Cauchy--Schwarz inequality and integrality give
\(m_j\in\{-1,0,1\}\). Consequently precisely two integers
\(m_j\) are nonzero. Call their indices \(u,v\). The two nonzero
integers give the required signs, while every other summand vanishes.
\(\square\)

**Lemma.** Let \(R\) be a finite reduced crystallographic root system.
For any \(\delta,u,v\in R\),
\[
\delta\in\operatorname{span}\{u,v\}
\quad\Longleftrightarrow\quad
\delta^\vee\in\operatorname{span}\{u^\vee,v^\vee\}.
\]
The spans are taken over the scalar field of the root space.

**Proof.** Let \(B_0\) be the canonical positive invariant form, and
let \(\Phi\) be its polarization from the root space to the coroot
space, characterized by
\[
\Phi(\eta)=\tfrac12B_0(\eta,\eta)\eta^\vee
\qquad(\eta\in R).
\]
The map \(\Phi\) is a linear isomorphism, and each displayed scalar
is nonzero. Therefore \(\Phi\) carries
\(\operatorname{span}\{u,v\}\) onto
\(\operatorname{span}\{u^\vee,v^\vee\}\), and it carries the line of
\(\delta\) onto the line of \(\delta^\vee\). This proves the
equivalence. \(\square\)

**Proposition.** Let \(\theta\) be an involution preserving a Cartan
subalgebra \(\mathfrak b\) of a complex semisimple Lie algebra.
Let \(u,v\) be orthogonal noncompact imaginary roots. Let
\(\beta,\delta\) be compact imaginary roots satisfying
\[
\ell(u)=\ell(v)=2\ell(\beta),\qquad
\ell(\delta)=\ell(\beta),
\]
and suppose that both \(\beta^\vee\) and \(\delta^\vee\) belong to
\(\operatorname{span}_{\mathbb C}\{u^\vee,v^\vee\}\). Then
\(\delta^\vee=\beta^\vee\) or
\(\delta^\vee=-\beta^\vee\).

**Proof.** The preceding lemma places \(\beta\) and \(\delta\) in
the span of \(u,v\). The squared-length lemma gives
\(\beta=(ru+sv)/2\) for signs \(r,s\in\{1,-1\}\).
The roots \(U=ru\) and \(V=sv\) are orthogonal noncompact imaginary
roots of the original long length. Moreover, \(U+V=2\beta\), and
\(\delta\) belongs to their span. The preceding plane uniqueness
proposition applied to \(\beta,U,V,\delta\) proves the assertion.
\(\square\)

**Lemma.** Let \(\mathfrak a\) be a split Cartan subalgebra of a
finite-dimensional real semisimple Lie algebra, let \(\theta\) be an
involution negating \(\mathfrak a\), and let \(S\) be a finite
strongly orthogonal family of roots. Suppose that a complex Lie algebra
automorphism \(c\) fixes the common root kernel pointwise, every
\(c(j^\vee)\) for \(j\in S\) is fixed by \(\theta\), and
\(\mathfrak b=c(\mathfrak a_{\mathbb C})\) is invariant. For every
root \(\beta\) of \(\mathfrak b\), there is a split root \(\alpha\)
such that
\[
\beta(cH)=\alpha(H)\qquad(H\in\mathfrak a),
\]
and \(\beta\) is imaginary if and only if
\[
\alpha=\sum_{j\in S}\frac{\langle\alpha,j^\vee\rangle}{2}j.
\]

**Proof.** The root correspondence supplies \(\alpha\). Write
\[
H=H_0+\sum_{j\in S}\frac{j(H)}2j^\vee,
\qquad H_0\in\bigcap_{j\in S}\ker j.
\]
The involution negates \(cH_0=H_0\) and fixes each \(c(j^\vee)\).
Consequently invariance of the transported root under \(\theta\) is
equivalent to the vanishing of \(\alpha\) on the common kernel.
Evaluating the displayed decomposition proves that this vanishing is
equivalent to the asserted root expansion. \(\square\)

**Lemma.** Let \(u,v\) be orthogonal roots of a crystallographic root
system, and suppose that \(\delta=(ru+sv)/2\) is a root for signs
\(r,s\in\{1,-1\}\). There is a root \(\alpha\) of the same length
as \(\delta\) satisfying \(u+v=2\alpha\).

**Proof.** Pairing with the end coroots gives
\(\langle\delta,u^\vee\rangle=r\) and
\(\langle\delta,v^\vee\rangle=s\). For the ordered sign pairs
\((1,1),(1,-1),(-1,1),(-1,-1)\), take
\(\alpha=\delta,s_v\delta,s_u\delta,-\delta\), respectively.
The reflection formula gives \(u+v=2\alpha\) in each case, and
Weyl invariance preserves the length. \(\square\)

**Lemma.** Let \(R\) be a finite reduced irreducible crystallographic
root system other than \(G_2\), and let \(\ell\) be squared root
length for a positive invariant form. For all roots \(i,j\) with
\(\ell(i)<\ell(j)\), one has \(\ell(j)=2\ell(i)\).

**Proof.** By irreducibility, there is a Weyl translate \(k\) of
\(j\) that is not orthogonal to \(i\). The classification of
crystallographic Cartan integers, together with
\(\ell(i)<\ell(k)\), gives
\(\langle i,k^\vee\rangle\in\{1,-1\}\). Exclusion of \(G_2\)
bounds the absolute value of \(\langle k,i^\vee\rangle\) by two.
The two Cartan integers have the same sign. Their absolute values
cannot both be one, since their ratio is \(\ell(k)/\ell(i)>1\).
Consequently that ratio is two. Weyl invariance gives
\(\ell(k)=\ell(j)\), completing the proof. \(\square\)


**Proposition (Conjugacy in the original central double cover).**
Let \(p:\widetilde G\to G\) be a smooth central double cover of
finite-dimensional real Lie groups with semisimple Lie algebras. Suppose
that \(G\) admits a faithful smooth real matrix representation. Let
\(\Theta\) be a smooth automorphism with smooth inverse whose
differential is a Cartan involution, and suppose that
\(K=G^\Theta\) is compact. Put \(\widetilde K=p^{-1}(K)\).
Let \(\vartheta\) be the Lie algebra automorphism defined by
\(dp\circ\vartheta=d\Theta\circ dp\), and write
\(\widetilde{\mathfrak k}\) for its fixed Lie subalgebra.
For \(j=1,2\), let \(\mathfrak b_j\) be a real Cartan subalgebra
such that \(\mathfrak t_j=\mathfrak b_j\cap
\widetilde{\mathfrak k}\) is self-centralizing in
\(\widetilde{\mathfrak k}\); that is,
\[
\{X\in\widetilde{\mathfrak k}:[X,\mathfrak t_j]=0\}
=\mathfrak t_j.
\]
There exists \(k\in\widetilde K^0\) such that
\(\operatorname{Ad}(k)\mathfrak b_1=\mathfrak b_2\).

**Proof.** The covering differential identifies the Killing forms and
intertwines the two involutions, so \(\vartheta\) is a Cartan
involution. The inverse image \(\widetilde K\) is compact because
\(p\) is a finite covering. Pull back the faithful matrix
representation along \(p\). The resulting smooth homomorphism has
finite kernel, hence injective differential. The adjoint action of
\(\widetilde K\) preserves \(\widetilde{\mathfrak k}\), and
\(\exp(tX)\in\widetilde K^0\) for every
\(X\in\widetilde{\mathfrak k}\) and \(t\in\mathbb R\), by
naturality of the exponential. The compact adjoint conjugacy theorem,
applied to the negative Killing form on
\(\widetilde{\mathfrak k}\), therefore conjugates
\(\mathfrak t_1\) to \(\mathfrak t_2\) by an element of
\(\widetilde K^0\). Each \(\mathfrak b_j\) is the centralizer
of \(\mathfrak t_j\) in the full real Lie algebra, by the
self-centralizing fixed-part lemma. The same adjoint action consequently
conjugates \(\mathfrak b_1\) to \(\mathfrak b_2\).
\(\square\)


**Proposition (A prescribed maximal-length generator in the cover).**
Retain the covering groups, involutions, compactness, and faithful
representation hypotheses of the preceding proposition. Let
\(\mathfrak a\) be a split real Cartan subalgebra of
\(\operatorname{Lie}(\widetilde G)\), negated by
\(\vartheta\). For each root \(\eta\) of \(\mathfrak a\),
fix a nonzero homomorphism
\(\varphi_\eta:\mathfrak{sl}_2(\mathbb R)\to
\operatorname{Lie}(\widetilde G)\) such that
\(\varphi_\eta(E)\) belongs to the \(\eta\)-root space and
\(\varphi_\eta(-A^{\mathsf T})=\vartheta\varphi_\eta(A)\)
for every \(A\in\mathfrak{sl}_2(\mathbb R)\). Put
\(Z_\eta=\varphi_\eta(E-F)\). Suppose that \(\alpha\) has
maximal canonical squared length among all roots of \(\mathfrak a\).
Let \(\mathfrak b\) be any \(\vartheta\)-stable real Cartan
whose fixed part is self-centralizing in
\(\widetilde{\mathfrak k}\). There are
\(k\in\widetilde K^0\) and a noncompact imaginary root
\(\beta\) of \(\mathfrak b_{\mathbb C}\) such that
\[
\beta^\vee=\operatorname{Ad}(k)(iZ_\alpha).
\]
The root \(\beta\) has maximal canonical squared length among
all roots of \(\mathfrak b_{\mathbb C}\).

**Proof.** The fundamental Cartan theorem with a prescribed
maximal-length root supplies a fundamental Cartan
\(\mathfrak b_1\) and a noncompact imaginary root there whose
coroot is \(iZ_\alpha\) and whose canonical squared length is
maximal. The preceding covering-group conjugacy proposition gives
\(k\in\widetilde K^0\) carrying \(\mathfrak b_1\) to
\(\mathfrak b\). Naturality of the adjoint action under \(p\),
and the identity \(\Theta(p(k))=p(k)\), show that
\(\operatorname{Ad}(k)\) commutes with \(\vartheta\).
Consequently the induced correspondence of roots preserves imaginary
roots and their compact or noncompact character. It also preserves
coroots and canonical squared root lengths. Transporting the selected
root proves the assertion. \(\square\)


**Proposition (Conjugacy into the split Cartan in the cover).**
Retain the covering-group hypotheses of the preceding two propositions.
Let \(\mathfrak a\) be a real Lie subalgebra negated by
\(\vartheta\), and let \(H\in\mathfrak a\) have centralizer
exactly \(\mathfrak a\) in \(\operatorname{Lie}(\widetilde G)\).
For every \(X\in\operatorname{Lie}(\widetilde G)\) satisfying
\(\vartheta X=-X\), there exists \(k\in\widetilde K^0\) with
\(\operatorname{Ad}(k)X\in\mathfrak a\).

**Proof.** Write \(B\) for the Killing form on the covering Lie
algebra. Its restriction to \(\widetilde{\mathfrak k}\) is
negative definite. The compact adjoint stationary-pairing theorem,
applied to \(B(H,\operatorname{Ad}(k)X)\) on
\(\widetilde K^0\), gives \(k\) such that
\[
B(H,[Z,\operatorname{Ad}(k)X])=0
\qquad(Z\in\widetilde{\mathfrak k}).
\]
Put \(Y=\operatorname{Ad}(k)X\). Since the adjoint action
commutes with \(\vartheta\), both \(H\) and \(Y\) are
negated by \(\vartheta\); hence \([H,Y]\) is fixed.
Taking \(Z=[H,Y]\) and using invariance of \(B\) gives
\(B([H,Y],[H,Y])=0\). Negative definiteness implies
\([H,Y]=0\), so \(Y\in\mathfrak a\).
The stationary-pairing theorem applies to the pullback of the faithful
base representation because that pullback has finite kernel and
injective differential; the required exponential paths lie in
\(\widetilde K^0\), as in the covering-group Cartan-conjugacy
proposition. \(\square\)

**Proposition (The maximal-length noncompact converse in the cover).**
Retain the covering-group hypotheses, split Cartan
\(\mathfrak a\), and normalized homomorphisms \(\varphi_\eta\)
of the prescribed-generator proposition. Let \(\mathfrak b\) be a
real Lie subalgebra whose complexification is a Cartan subalgebra.
Let \(\beta\) be a noncompact root of
\(\mathfrak b_{\mathbb C}\) having maximal canonical squared
length among its roots. Then there exist \(k\in\widetilde K^0\)
and a root \(\alpha\) of \(\mathfrak a\) such that
\[
\operatorname{Ad}(k)\beta^\vee=iZ_\alpha
\quad\text{or}\quad
\operatorname{Ad}(k)\beta^\vee=-iZ_\alpha.
\]

**Proof.** The maximal-length noncompact-coroot theorem supplies a real
\(\mathfrak{sl}_2\)-triple \((H,X,Y)\) with
\(\vartheta H=-H\), \(\vartheta X=-Y\), and
\(\beta^\vee=i(X-Y)\). The adjoint eigenspace of \(H\) for
the eigenvalue \(2\) is the real line spanned by \(X\).
Choose a regular element of the split Cartan, whose centralizer is that
Cartan, and apply the preceding proposition to conjugate \(H\) into
\(\mathfrak a\). The conjugated triple remains compatible with
\(\vartheta\), and its eigenspace for the eigenvalue \(2\) remains
one-dimensional. Sign uniqueness of normalized root triples therefore
identifies its compact generator with \(Z_\alpha\) or
\(-Z_\alpha\) for some root \(\alpha\). Complex linearity
of the adjoint action gives the asserted equality. \(\square\)
