---
id: unitary_shimura.symplectic_compact_cartan
title: The compact diagonal Cartan of the real symplectic group
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.symplectic_center
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticCompactCartan
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticSignConjugacy
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanRealSpectrum
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixDifferential
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticFamilyDifferential
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixRootVectors
  declarations:
    - Langlands.RealCoveringGroups.mem_range_symplecticCorootSigns_iff
    - Langlands.RealCoveringGroups.exists_conj_mem_symplecticCorootSigns_of_sq_eq_one
    - Langlands.RealCoveringGroups.natCard_symplecticCorootSigns
    - Langlands.RealCoveringGroups.exists_map_eq_symplecticCorootSigns_of_sq_eq_one_of_natCard
    - Langlands.RealCoveringGroups.exists_eq_comap_symplecticCorootSigns_of_sq_eq_one_of_natCard
    - Langlands.RealCoveringGroups.exists_conj_isDiag_symplectic_of_iSup_eigenspace_eq_top
    - Langlands.RealCoveringGroups.exists_equiv_symplectic_diagonal_of_abelian_centralizer
    - Langlands.RealCoveringGroups.mem_range_symplecticCorootSigns_iff_isDiag_and_sq_eq_one
    - Langlands.RealCoveringGroups.exists_eq_comap_symplecticCorootSigns_of_centralizer
    - Langlands.RealCoveringGroups.iSup_eigenspace_toEnd_eq_top_of_splitCartan
    - Langlands.RealCoveringGroups.iSup_eigenspace_toLin'_exp_eq_top
    - Langlands.RealCoveringGroups.mem_symplecticLie_iff_exp_smul_mem
    - Langlands.RealCoveringGroups.fromBlocks_mem_symplecticLie_iff
    - Langlands.RealCoveringGroups.exists_symplectic_exponentialHom
    - Langlands.RealCoveringGroups.isDiag_of_exp_smul_isDiag
    - Langlands.RealCoveringGroups.mem_cartan_iff_symplecticLieEquiv_isDiag
    - Langlands.RealCoveringGroups.exists_symplecticLieEquiv_of_continuous_group_iso
    - Langlands.RealCoveringGroups.exists_symplecticLieEquiv_with_diagonal_cartan
    - Langlands.RealCoveringGroups.symplecticMatrixRootVector_transpose
    - Langlands.RealCoveringGroups.symplecticMatrixRootVector_long_difference
    - Langlands.RealCoveringGroups.symplecticMatrixRootVector_sum_difference
    - Langlands.RealCoveringGroups.symplecticMatrixRootVector_mem
    - Langlands.RealCoveringGroups.symplecticMatrixRootVector_apply
    - Langlands.RealCoveringGroups.lie_symplecticMatrixRootVector
    - Langlands.RealCoveringGroups.lie_lie_symplecticMatrixRootVector
    - Langlands.RealCoveringGroups.symplecticMatrixRootVector_mul_coeff_eq_one
    - Langlands.RealCoveringGroups.diagonal_eq_symplecticDiagonalCoordinate
    - Langlands.RealCoveringGroups.exists_smul_symplecticMatrixRootVector_of_mem_rootSpace
    - Langlands.RealCoveringGroups.exists_symplecticMatrixRootVector_coefficients_at_positions
    - Langlands.RealCoveringGroups.exists_symplecticMatrixRootVector_of_opposite_pair
    - Langlands.RealCoveringGroups.exists_symplectic_root_of_difference
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The compact diagonal Cartan of the real symplectic group

**Proposition.** Let \(H\) be a subgroup of \(\operatorname{Sp}(2n,\mathbb R)\)
such that \(h^2=1\) for all \(h\in H\). Then \(H\) is conjugate into the
standard subgroup of diagonal symplectic sign matrices.

**Proof.** The involution identity implies \(H\) is abelian, since
\(ab=(ab)^{-1}=b^{-1}a^{-1}=ba\). Each element is diagonalizable over
\(\mathbb R\), with eigenvalues in \(\{1,-1\}\), so the defining real
representation is spanned by its joint eigenspaces. Write \(\omega\)
for the standard alternating form. Every \(h\in H\) preserves \(\omega\)
and satisfies \(h=h^{-1}\), so \(\omega(hv,w)=\omega(v,hw)\).
For vectors in distinct joint eigenspaces, choose an element on which
the eigenvalues differ. The identity shows that the vectors are
orthogonal for \(\omega\). The homogeneous symplectic-basis theorem
therefore supplies a symplectic basis of joint eigenvectors. In that
basis every element of \(H\) is diagonal and squares to \(1\).
The diagonal symplectic relations pair the signs, yielding membership
in the standard sign subgroup. \(\square\)

**Corollary.** The standard sign subgroup has order \(2^n\). If \(H\)
in the proposition has order \(2^n\), it is conjugate onto that subgroup.
If \(H\) is a subgroup of a topological group identified with
\(\operatorname{Sp}(2n,\mathbb R)\) by a topological group isomorphism,
the isomorphism can be chosen to identify \(H\) with the standard
sign subgroup under the same two hypotheses on \(H\).

**Proof.** Evaluation at \(-1\) on the standard cocharacter lattice
\(\mathbb Z^n\) has kernel \(2\mathbb Z^n\). Thus its image has order
\(2^n\), and the inclusion from the proposition is an equality when
the two finite subgroups have equal order. In the transported case,
compose the given isomorphism with the inner conjugation. Left and
right multiplication by fixed symplectic matrices are continuous,
as are their inverses. \(\square\)

**Proposition.** If \(s\in\operatorname{Sp}(2n,\mathbb R)\) is
diagonalizable over \(\mathbb R\), then some symplectic conjugate of
\(s\) is diagonal. Suppose \(G\) is identified with this symplectic
group by a topological group isomorphism and \(z\in G\) corresponds
to \(s\). If the square-one elements of \(Z_G(z)\) form a
subgroup \(M\), the isomorphism can be chosen to identify \(M\) with
the full standard sign Cartan.

**Proof.** Let \(v,w\) be eigenvectors with eigenvalues \(\lambda,\mu\),
respectively, and let \(\omega\) denote the standard alternating form.
Then \(\omega(v,w)=\omega(sv,sw)=\lambda\mu\omega(v,w)\).
Thus the eigenspaces are orthogonal except between inverse eigenvalues.
The homogeneous symplectic-basis theorem gives a symplectic eigenbasis.
In that basis the sign subgroup centralizes \(s\). Its inverse image in
\(G\) is contained in \(M\), so \(|M|\geq2^n\). Conversely, the
conjugacy theorem for square-one subgroups gives \(|M|\leq2^n\).
The two orders coincide, and the preceding corollary identifies \(M\)
with the full sign subgroup. \(\square\)

**Corollary.** If the centralizer of \(s\) is abelian, the symplectic
conjugation diagonalizing \(s\) sends its full centralizer to the
diagonal symplectic subgroup.

**Proof.** After diagonalizing \(s\), all diagonal symplectic matrices
commute with it. Among them take the matrix with entries \(i+2\) and
\((i+2)^{-1}\) on the two coordinates of the \(i\)-th symplectic pair,
indexed by \(0\leq i<n\). The entries are pairwise distinct. Every
element of the abelian centralizer commutes with this matrix, so its
off-diagonal entries vanish. The square-one elements of the diagonal
symplectic subgroup are the paired sign matrices. \(\square\)

**Lemma.** Let \(\mathfrak g\) be a finite-dimensional real Lie algebra
with nondegenerate Killing form, and let \(\mathfrak a\) be a split Cartan
subalgebra. In any finite-dimensional real representation \(\rho\) of
\(\mathfrak g\), each \(\rho(X)\), \(X\in\mathfrak a\), is diagonalizable
over \(\mathbb R\). The same assertion holds for \(\exp(\rho(X))\).

**Proof.** The integral weight decomposition for each rank-one subalgebra
gives a real eigenspace decomposition for the image of each coroot.
These images commute because \(\mathfrak a\) is abelian. Their joint
eigenspaces therefore span the representation. The coroots span
\(\mathfrak a\), so every vector in a joint eigenspace is an eigenvector
of \(\rho(X)\). If its eigenvalue is \(t\), the exponential series acts
on that vector by \(\exp(t)\). \(\square\)

**Lemma.** Write \(J=\begin{pmatrix}0&-I\\ I&0\end{pmatrix}\) for the
standard alternating form. A real matrix \(X\) satisfies
\(X^{\mathsf T}J+JX=0\) if and only if
\(\exp(tX)\in\operatorname{Sp}(2n,\mathbb R)\) for every \(t\in\mathbb R\).
In block coordinates the equation is equivalent to
\[
X=\begin{pmatrix}A&B\\ C&-A^{\mathsf T}\end{pmatrix},
\qquad B^{\mathsf T}=B,\quad C^{\mathsf T}=C.
\]

**Proof.** Differentiating
\(\exp(tX)^{\mathsf T}J\exp(tX)=J\) at \(t=0\) gives the equation.
Conversely, \(JX=-X^{\mathsf T}J\) implies
\(J\exp(tX)=\exp(-tX^{\mathsf T})J\) by the exponential series.
Multiplication on the left by \(\exp(tX^{\mathsf T})\) proves
preservation of \(J\). The block equations follow by multiplication.
Since the scalar multiples of \(X\) commute, the resulting exponential
line is a continuous homomorphism from \((\mathbb R,+)\) to the
symplectic group. \(\square\)

**Proposition.** Let \(G\) be a finite-dimensional real Lie group and
let \(e:G\to\operatorname{Sp}(2n,\mathbb R)\) be a topological group
isomorphism. The differential of \(e\) in the defining matrix
representation gives a Lie algebra isomorphism
\(d:\mathfrak g\to\mathfrak{sp}(2n,\mathbb R)\) satisfying
\[
e(\exp_G(tX))=\exp(t\,dX)
\qquad (X\in\mathfrak g,\ t\in\mathbb R).
\]
If the inclusion of a Lie subgroup \(A\) has differential with image a
Cartan subalgebra \(\mathfrak a\), and \(e(A)\) consists of diagonal
matrices, then \(d\) maps \(\mathfrak a\) onto the diagonal subalgebra
of \(\mathfrak{sp}(2n,\mathbb R)\).

**Proof.** The composite into the group of matrix units is a faithful
smooth homomorphism, so its differential is injective. Naturality of
exponentiation gives the displayed equality, and differentiation of
the symplectic form relation places the image in
\(\mathfrak{sp}(2n,\mathbb R)\). Conversely, for
\(Y\in\mathfrak{sp}(2n,\mathbb R)\) the curve
\(t\mapsto e^{-1}(\exp(tY))\) is a continuous one-parameter subgroup.
It is therefore smooth. Differentiating its image at zero gives \(Y\)
and proves surjectivity.

For \(X\in\mathfrak a\), the exponential line of \(X\) lies in \(A\).
Its image is diagonal, so \(dX\) is diagonal by differentiation at
zero. Conversely, if \(dX\) is diagonal, then it commutes with
\(d\mathfrak a\). The injectivity of \(d\) implies that \(X\)
centralizes \(\mathfrak a\), and the self-normalizing property of a
Cartan subalgebra gives \(X\in\mathfrak a\). \(\square\)

**Lemma.** Let \(\mathfrak a\) be a split Cartan subalgebra of a
finite-dimensional real Lie algebra \(\mathfrak g\) with nondegenerate
Killing form. Suppose a Lie algebra isomorphism
\(d:\mathfrak g\to\mathfrak{sp}(2n,\mathbb R)\) sends \(\mathfrak a\)
into the diagonal subalgebra. For every root \(\alpha\) of
\(\mathfrak a\), let \(X\in\mathfrak g_\alpha\setminus\{0\}\) and
\(Y\in\mathfrak g_{-\alpha}\setminus\{0\}\) satisfy
\([[X,Y],X]=2X\). Then there are distinct positions \(p,q\) in the
defining representation and \(c\in\mathbb R^\times\) such that
\[
 dX=cE_{pq}^{\mathrm{sp}},\qquad dY=c^{-1}E_{qp}^{\mathrm{sp}}.
\]
Here \(E_{pq}^{\mathrm{sp}}\) is the matrix with entry one at \((p,q)\),
with the paired entry required by the symplectic block equations, and
with all other entries zero. When the paired position coincides with
\((p,q)\), the matrix has only one nonzero entry.

**Proof.** The diagonal entries of \(dH\), \(H\in\mathfrak a\), occur in
opposite pairs. Choose a position \((p,q)\) where \(dX\) is nonzero. The
\((p,q)\)-entry of \([dH,dX]=\alpha(H)dX\) shows that
\(\alpha(H)=(dH)_{pp}-(dH)_{qq}\) for every \(H\). Since
\(\alpha\ne0\), one has \(p\ne q\). The same signed difference occurs at
the paired entry of \(E_{pq}^{\mathrm{sp}}\), so its inverse image under
\(d\) lies in \(\mathfrak g_\alpha\). Its transpose is
\(E_{qp}^{\mathrm{sp}}\) and has weight \(-\alpha\). The two root spaces
are one-dimensional. Thus \(dX=cE_{pq}^{\mathrm{sp}}\) and
\(dY=bE_{qp}^{\mathrm{sp}}\) for nonzero \(b,c\).

Put \(E=E_{pq}^{\mathrm{sp}}\) and \(F=E_{qp}^{\mathrm{sp}}\).
Multiplication of the matrix units gives \(E^2=0\) and \(EFE=E\),
whence \([[E,F],E]=2E\). The normalization of \(X,Y\) now gives
\(2c^2bE=2cE\), so \(cb=1\). \(\square\)

The same argument applies at any specified pair \((p,q)\) representing
the root functional. The corresponding standard root matrix already has
the required weight, so the one-dimensional root-space comparison
applies at those positions.

**Corollary.** If \(d\) maps \(\mathfrak a\) onto the full diagonal
symplectic Lie algebra, then for each pair of distinct indices \(i,j\),
the difference of the \(i\)-th and \(j\)-th coordinates of the first
diagonal block is an actual root of \(\mathfrak a\).

**Proof.** The matrix \(E_{i^+j^+}^{\mathrm{sp}}\), where \(i^+,j^+\)
denote the positions in the first block, is a nonzero eigenvector
for that functional by the diagonal commutator formula. The functional
is nonzero since it takes value one on the diagonal Lie matrix with
entries \(1,-1\) on the \(i\)-th symplectic pair and zero elsewhere.
Pulling back along \(d\) gives the claimed root. \(\square\)

Let \(I\) be a finite set, and let \(\operatorname{Sp}(2|I|,\mathbb R)\)
be the actual real matrix group preserving
\(J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}\).
Let \(A\) be its diagonal subgroup and let \(K\) consist of its
orthogonal matrices. Write
\[
D(x)=\operatorname{diag}\bigl((-1)^{x_i}\bigr)_{i\in I},
 \qquad q(x)=\operatorname{diag}(D(x),D(x)),
\qquad x\in\mathbb Z^I,
\]
for the existing integral-cocharacter evaluation at minus one.

**Proposition.** The standard compact diagonal Cartan is exactly the
cocharacter image:
\[
A\cap K=q(\mathbb Z^I).
\]
Equivalently, a symplectic matrix \(g\) is diagonal and satisfies
\(gg^{\mathsf T}=1\) if and only if \(g=q(x)\) for some integral tuple
\(x\).

**Proof.** Each \(q(x)\) is diagonal, with paired sign entries, and hence
is orthogonal. Conversely, write a diagonal symplectic matrix as
\(g=\operatorname{diag}(a_i,b_i)\). The symplectic equation gives
\(b_i a_i=1\). Orthogonality gives \(a_i^2=b_i^2=1\).
Thus \(b_i=a_i\) and \(a_i\in\{1,-1\}\). Set \(x_i=0\) when
\(a_i=1\), and \(x_i=1\) otherwise. Then \(g=q(x)\).
\(\square\)

**Scope.** This is an equality for the standard matrix Cartan and standard
orthogonal compact group. It does not identify an arbitrarily prescribed
split Cartan and Cartan involution with this pair. The comparison with the
projected center of its covering inverse image is a separate assertion.
The original exceptional central-character classification remains outstanding.

