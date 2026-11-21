---
id: unitary_shimura.algebraic_imaginary_centralizer
title: The Algebraic Subgroup of the Imaginary-Parameter Centralizer
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - affine_group_schemes.closed_normal_subgroups
  - reductive_groups.split_maximal_torus_definition
  - unitary_shimura.imaginary_parameter_group_centralizer
  - unitary_shimura.imaginary_parameter_centralizer
  - unitary_shimura.algebraic_cartan_lie_comparison
  - unitary_shimura.root_endpoint_and_weyl_comparisons
lean:
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicImaginaryCentralizer
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryLeviMaximalTorus
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRealPointCentralizer
  declarations:
    - Langlands.RealCoveringGroups.algebraicRealPointCentralizer
    - Langlands.RealCoveringGroups.isClosedSubgroupScheme_algebraicRealPointCentralizer
    - Langlands.RealCoveringGroups.subgroupSchemePoints_algebraicRealPointCentralizer
    - Langlands.RealCoveringGroups.mem_algebraicRealPointCentralizer_affineLine_iff
    - Langlands.RealCoveringGroups.mem_algebraicRealPointCentralizer_splitTorus
    - Langlands.RealCoveringGroups.mem_algebraicRealPointCentralizer_iff_diagonal_blocks
    - Langlands.RealCoveringGroups.mem_algebraicCentralizer_exp_splitTorus
    - Langlands.RealCoveringGroups.exists_original_splitMaximalTorus_exp_centralizer
    - Langlands.RealCoveringGroups.algebraicRealPointCentralizer_exp_le_of_splitTorus
    - Langlands.RealCoveringGroups.algebraicRealPointCentralizer_exp_eq_of_splitTorus
    - Langlands.RealCoveringGroups.exists_splitSubtorus_algebraicCentralizer_exp
    - Langlands.RealCoveringGroups.exists_cocharacter_algebraicCentralizer_exp
    - Langlands.RealCoveringGroups.exists_diagonal_cocharacter_algebraicCentralizer_exp
    - Langlands.RealCoveringGroups.exists_ordered_diagonal_cocharacter_algebraicCentralizer_exp
    - Langlands.RealCoveringGroups.centralizer_exp_line_eq_singleton_of_splitTorus
    - Langlands.RealCoveringGroups.subgroupSchemePoints_algebraicCentralizer_exp_of_splitTorus
    - Langlands.RealCoveringGroups.subgroupSchemePoints_algebraicCentralizer_imaginaryParameter
    - Langlands.RealCoveringGroups.mem_algebraicCentralizer_affineLine_exp_iff
    - Langlands.RealCoveringGroups.mem_algebraicCentralizer_rootCurve_iff
    - Langlands.RealCoveringGroups.existsUnique_algebraicCentralizer_rootCurve
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 8, centralizer of the imaginary part preceding equation (8.2)
---

# The Algebraic Subgroup of the Imaginary-Parameter Centralizer

Let \(G\) be a smooth affine real algebraic group, let \(A\to G\) be a
homomorphism from a split real torus, and let \(H\) belong to the image of
its differential. Write \(s=\exp H\in G(\mathbb R)\). The algebraic
centralizer \(Z_G(s)\) is the equalizer of conjugation by \(s\) and the
identity morphism of \(G\).

If \(A\hookrightarrow G\) is a geometrically maximal split torus,
its factorization through \(Z_G(s)\) exhibits a geometrically
maximal split torus of \(Z_G(s)\). Indeed, the torus centralizes
\(s\) after every base change. The factorization defines the same
torus with its closed inclusion in the centralizer, and geometric
maximality follows from
[[node:reductive_groups.split_maximal_torus_definition|maximality in a closed intermediate subgroup]].

**Lemma.** Let \(f\colon G\hookrightarrow\mathrm{GL}_{n,\mathbb R}\)
be a closed immersion, and suppose that \(f(s)\) is diagonal with
entries \(a_i\in\mathbb R\). For every commutative real algebra \(B\),
a point \(x\in G(B)\) belongs to \(Z_G(s)(B)\) if and only if
\(f(x)_{ij}=0\) for all \(i,j\) with \(a_i\ne a_j\).

**Proof.** The closed immersion is injective on \(B\)-points. Thus the
condition is equivalent to commutation of \(f(x)\) with the diagonal
matrix obtained from \(f(s)\) by base change to \(B\). In the
\((i,j)\)-entry, commutation is equivalent to
\((a_i-a_j)f(x)_{ij}=0\), where the scalar acts through the structure
map \(\mathbb R\to B\). If \(a_i=a_j\), the equation is automatic. If
\(a_i\ne a_j\), the scalar is a unit in \(B\), which proves the
equivalence.
\(\square\)

**Proposition.** The group \(Z_G(s)\) is a closed subgroup scheme of
\(G\). Its real points, regarded as a subgroup of \(G(\mathbb R)\), are
the centralizer of \(\exp(\mathbb R H)\).

**Proof.** The equalizer subgroup is closed because \(G\) is separated.
Its real points are the elements of \(G(\mathbb R)\) fixed by conjugation
by \(s\), equivalently the elements commuting with \(s\).

Choose a faithful algebraic matrix realization of \(G\) in which the
image of \(A\) is diagonal. By naturality of the exponential, the image of
\(\exp(tH)\) is diagonal for every real \(t\). The matrix of the
infinitesimal generator is therefore diagonal with real entries
\(w_1,\ldots,w_n\). The image of \(\exp(tH)\) has diagonal entries
\(e^{tw_1},\ldots,e^{tw_n}\). A matrix \(M\) commutes with the image of
\(s\) if and only if \(M_{ij}=0\) whenever \(w_i\ne w_j\), by
injectivity of the real exponential. The same condition implies that
\(M\) commutes with every diagonal matrix in the exponential line.
Faithfulness gives the asserted equality in \(G(\mathbb R)\).
\(\square\)

**Proposition.** Retain the hypotheses on \(G\), \(A\), and \(H\).
For all \(s,t\in\mathbb R\) with \(s\ne0\),
\[
Z_G(\exp(sH))\subseteq Z_G(\exp(tH))
\]
as subgroup schemes of \(G\). If \(t\ne0\), the two subgroup schemes
are equal.

**Proof.** Use the diagonal realization from the preceding proof and
let \(B\) be a commutative real algebra. If \(w_i\ne w_j\), then
\(e^{sw_i}-e^{sw_j}\) is a nonzero real number, so its image in \(B\)
is a unit. The matrix of a \(B\)-point centralizing \(\exp(sH)\)
therefore has zero \((i,j)\)-entry for every such pair. It follows
that the matrix commutes with the image of \(\exp(tH)\). A closed
immersion is injective on \(B\)-points, so the original point
centralizes \(\exp(tH)\).

The source centralizer is affine, since it is a closed subgroup
scheme of \(G\). Taking \(B\) to be its coordinate algebra, the
inclusion of the source centralizer in \(G\) is a \(B\)-point. The
calculation shows that this inclusion equalizes conjugation by
\(\exp(tH)\) and the identity. It therefore factors through
\(Z_G(\exp(tH))\) as a homomorphism of group schemes. When \(t\ne0\),
interchanging \(s\) and \(t\) gives the reverse inclusion.
\(\square\)

**Proposition.** Suppose further that \(A\to G\) is a closed immersion.
There exists a closed split subtorus \(D\subseteq A\) such that for
every commutative real algebra \(B\),
\[
Z_G(\exp H)(B)=\{g\in G(B):dg=gd\text{ for every }d\in D(B)\}.
\]

**Proof.** The exponential line lifts to \(A(\mathbb R)\) by naturality.
Apply the real diagonal exponential construction of
[[node:unitary_shimura.algebraic_cartan_lie_comparison]] in the faithful
diagonal realization of \(A\). The resulting subtorus contains the lifted
line. Over every \(B\), its matrices are diagonal, and the \(i\)-th and
\(j\)-th entries agree whenever \(w_i=w_j\). A point centralizing \(\exp H\)
has vanishing matrix entries at all pairs with \(w_i\ne w_j\), by the
preceding argument. Its matrix therefore commutes with every matrix
from \(D(B)\). Conversely, the base change of \(\exp H\) belongs to
\(D(B)\), so every point centralizing \(D(B)\) centralizes \(\exp H\).
\(\square\)

**Proposition.** Under the same hypotheses there exists an algebraic
cocharacter \(c\colon\mathbb G_m\to A\) such that for every real unit
\(u>1\),
\[
Z_G(c(u))=Z_G(\exp H)
\]
as closed subgroup schemes of \(G\). Here \(c(u)\) is viewed in \(G\) by
the given inclusion of \(A\).

**Proof.** Apply the integral cocharacter construction of
[[node:unitary_shimura.algebraic_cartan_lie_comparison]] to the lift of
the exponential line to \(A\). The resulting cocharacter has integer
weights \(m_i\) with the same strict comparisons and equalities as the
real weights \(w_i\). Since \(u>1\), one has \(u^{m_i}=u^{m_j}\) if and
only if \(m_i=m_j\). Thus the equalities among the diagonal entries of
\(c(u)\) and of \(\exp H\) occur at precisely the same pairs of indices.
Over every commutative real algebra, the two commutation conditions are
therefore identical by the preceding matrix calculation. Testing on
the coordinate algebras of the two centralizers gives the two
inclusions of subgroup schemes.
\(\square\)

Suppose that the real Lie algebra of \(G(\mathbb R)\) is semisimple and
that the differential image of \(A\) is its split Cartan subalgebra
\(\mathfrak a\). For a real-linear map \(\nu\colon\mathfrak a\to\mathbb C\),
let \(H_\nu\in\mathfrak a\) be the dual of \(\operatorname{Im}\nu\) under
the restriction of the Killing form. The proposition identifies the group
centralizer of the imaginary parameter with
\(Z_G(\exp H_\nu)(\mathbb R)\). The ambient tangent set of this subgroup
is described by [[node:unitary_shimura.imaginary_parameter_group_centralizer]].

**Proposition.** Retain the preceding hypotheses and write
\(C=Z_G(\exp H_\nu)\). The morphism \(A\to G\) factors through \(C\).
For each root \(\alpha\) of \(\mathfrak a\) in \(\operatorname{Lie}(G(\mathbb R))\),
let \(X_\alpha\) be a nonzero vector in the \(\alpha\)-root space. There
is a unique algebraic morphism \(u_\alpha\colon\mathbb A^1_{\mathbb R}\to G\)
such that \(u_\alpha(t)=\exp(tX_\alpha)\) for every real \(t\). This
morphism factors through \(C\) if and only if
\(\operatorname{Im}\nu(\alpha^\vee)=0\), where \(\alpha^\vee\) is the
canonical Lie coroot.

**Proof.** Naturality of the exponential implies that \(\exp H_\nu\) is
the image of a real point of \(A\). For every real test scheme, points of
\(A\) commute with the base change of that point, because \(A\) is
commutative. Thus \(A\to G\) factors through the equalizer defining \(C\).

Choose \(Y\in\mathfrak a\) with \(\alpha(Y)\ne0\). Then
\([Y,X_\alpha]=\alpha(Y)X_\alpha\), so the algebraic root-curve
construction in [[node:unitary_shimura.root_endpoint_and_weyl_comparisons]]
gives \(u_\alpha\). Uniqueness follows from equality at every real
parameter because \(G\) is affine. The two morphisms from
\(\mathbb A^1_{\mathbb R}\) obtained by composing
\(u_\alpha\) with the identity and with conjugation by \(\exp H_\nu\)
agree if and only if they agree at every real parameter. Indeed, \(G\)
is affine, and a real polynomial that vanishes at every real number is
zero. Thus factorization is equivalent to containment of the real
exponential curve in \(C(\mathbb R)\). In that case the tangent of the
curve at zero gives \([H_\nu,X_\alpha]=0\) by the ambient tangent-set
calculation. Conversely, if this bracket vanishes, the exponentials of
all real multiples of \(H_\nu\) and \(X_\alpha\) commute by passage to
a faithful matrix representation. The preceding proposition then gives
containment in \(C(\mathbb R)\). Since \(X_\alpha\ne0\), the bracket
criterion is equivalent to \(\operatorname{Im}\nu(\alpha^\vee)=0\)
by [[node:unitary_shimura.imaginary_parameter_centralizer]].
\(\square\)
