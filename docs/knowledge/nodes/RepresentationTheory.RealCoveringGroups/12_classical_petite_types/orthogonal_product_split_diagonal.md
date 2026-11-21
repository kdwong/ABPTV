---
id: unitary_shimura.orthogonal_product_split_diagonal
title: Split diagonal directions in compact orthogonal products
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.classical_signed_weyl_groups
- unitary_shimura.exterior_tensor_sign_invariants
- unitary_shimura.signed_subset_representations
- classical_and_exceptional_groups.type_b_matrix_involution
- classical_and_exceptional_groups.type_b_matrix_root_system
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductSplitDiagonal
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalPairedLieCoordinates
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalDiagonalLieCentralizer
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalMatrixGraph
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductSplitNormalizer
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalQuarterCartanAction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSplitNormalizer
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDSplitNormalizer
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductExteriorAction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductSplitCartan
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalSplitCartanExponential
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalSplitCartanCentralizer
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalSplitCartanRealization
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalOrthogonalSplitCartan
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactNormalizerImage
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalNormalizer
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactProductProjection
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactProductCover
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductCartanKernel
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalSphericalMultiplicityTransport
  declarations:
  - Langlands.RealCoveringGroups.typeBEquivSo'_diagonalCartan
  - Langlands.RealCoveringGroups.typeBEquivSo'_matrixInvolution
  - Langlands.RealCoveringGroups.exists_orthogonalMatrixGraph_of_lieEquiv
  - Langlands.RealCoveringGroups.eq_smul_one_of_commutes_skewAdjoint_diagonal
  - Langlands.RealCoveringGroups.eq_one_or_neg_one_of_commutes_skewAdjoint_diagonal
  - Langlands.RealCoveringGroups.exists_orthogonalMatrixGraph_of_diagonal_lieEquiv
  - Langlands.RealCoveringGroups.exists_orthogonalMatrixHom_of_odd_diagonal_lieEquiv
  - Langlands.RealCoveringGroups.orthogonalProductSplitDiagonal
  - Langlands.RealCoveringGroups.orthogonalProduct_preserves_splitDiagonal_iff
  - Langlands.RealCoveringGroups.orthogonalProduct_splitDiagonal_action_of_signedColumns
  - Langlands.RealCoveringGroups.orthogonalProduct_centralizes_splitDiagonal_iff
  - Langlands.RealCoveringGroups.orthogonalProductSplitNormalizer
  - Langlands.RealCoveringGroups.orthogonalProduct_mem_splitNormalizer_iff
  - Langlands.RealCoveringGroups.orthogonalProductSplitWeylAction
  - Langlands.RealCoveringGroups.orthogonalProductSplitWeylAction_apply
  - Langlands.RealCoveringGroups.exists_orthogonalSplitNormalizer_of_cartan_intertwines
  - Langlands.RealCoveringGroups.orthogonalProductSplitWeylAction_eq_of_signedColumns
  - Langlands.RealCoveringGroups.orthogonalProductSplitWeylAction_mem_ker_iff
  - Langlands.RealCoveringGroups.typeB_splitWeylAction_surjective
  - Langlands.RealCoveringGroups.typeB_splitWeylAction_kernel_block
  - Langlands.RealCoveringGroups.typeB_splitWeylAction_block
  - Langlands.RealCoveringGroups.typeB_splitWeylEquiv
  - Langlands.RealCoveringGroups.typeD_splitNormalizer_exchange
  - Langlands.RealCoveringGroups.typeD_splitWeylAction_exchange
  - Langlands.RealCoveringGroups.typeD_splitWeylAction_even
  - Langlands.RealCoveringGroups.typeD_splitWeylAction
  - Langlands.RealCoveringGroups.typeD_splitWeylAction_surjective
  - Langlands.RealCoveringGroups.typeD_splitWeylEquiv
  - Langlands.RealCoveringGroups.exteriorTensor_signedPair_diagonal
  - Langlands.RealCoveringGroups.exteriorTensorDiagonal_intertwines_signedPair
  - Langlands.RealCoveringGroups.orthogonalProductBlockMatrix
  - Langlands.RealCoveringGroups.orthogonalProductBlockMatrix_injective
  - Langlands.RealCoveringGroups.orthogonalSplitCartanMatrix
  - Langlands.RealCoveringGroups.orthogonalSplitCartanMatrix_blocks
  - Langlands.RealCoveringGroups.orthogonalSplitCartanMatrices
  - Langlands.RealCoveringGroups.orthogonalProduct_preserves_splitCartanMatrices_iff
  - Langlands.RealCoveringGroups.orthogonalProduct_fixes_splitCartanMatrices_iff
  - Langlands.RealCoveringGroups.orthogonalProductBlockMatrix_mem_splitCartanMatrices_iff
  - Langlands.RealCoveringGroups.orthogonalProduct_mem_splitNormalizer_of_matrix_mem_splitCartan
  - Langlands.RealCoveringGroups.orthogonalProductSplitWeylAction_mem_ker_of_matrix_mem_splitCartan
  - Langlands.RealCoveringGroups.typeD_splitWeylAction_mem_ker_iff_cartan
  - Langlands.RealCoveringGroups.typeB_splitWeylAction_mem_ker_iff_cartan
  - Langlands.RealCoveringGroups.mem_orthogonalSplitCartan_iff_matrix
  - Langlands.RealCoveringGroups.mem_normalizer_iff_orthogonalProduct_mem_splitNormalizer
  - Langlands.RealCoveringGroups.orthogonalSplitCartanMatrix_cosh_sinh_add
  - Langlands.RealCoveringGroups.commute_orthogonalSplitCartanMatrix_splitDirection
  - Langlands.RealCoveringGroups.mem_orthogonalSplitCartanMatrices_iff_commute
  - Langlands.RealCoveringGroups.orthogonalSplitCartan_preimage_and_directions
  - Langlands.RealCoveringGroups.originalSplitTorus_orthogonal_preimage_and_directions
  - Langlands.RealCoveringGroups.exists_orthogonalProductCompactWeylEquiv_of_range_preimage
  - Langlands.RealCoveringGroups.exists_typeBCompactWeylEquiv_on_originalIdentityComponent
  - Langlands.RealCoveringGroups.exists_orthogonalCompactProductProjection
  - Langlands.RealCoveringGroups.matrixGroupLieDifferential_eq_compactProductBlocks
  - Langlands.RealCoveringGroups.exists_orthogonalCompactProductCover
  - Langlands.RealCoveringGroups.exp_orthogonalSplitCartanDirection
  - Langlands.RealCoveringGroups.exists_exp_orthogonalSplitCartanDirection_toBlocks₁₂
  - Langlands.RealCoveringGroups.exists_orthogonalSplitCartan_realized_toBlocks₁₂
  - Langlands.RealCoveringGroups.mem_normalizer_iff_orthogonalProduct_mem_splitNormalizer_of_preimage
  - Langlands.RealCoveringGroups.exists_orthogonalProductNormalizerProjection_of_matrix
  - Langlands.RealCoveringGroups.exists_orthogonalProductNormalizerProjection_of_preimage
  - Langlands.RealCoveringGroups.exists_orthogonalProductCompactWeylEquiv_of_matrix
  - Langlands.RealCoveringGroups.exists_orthogonalProductSphericalMultiplicityEquiv_of_matrix
  - Langlands.RealCoveringGroups.exists_orthogonalProductSphericalMultiplicityEquiv_of_preimage
  - Langlands.RealCoveringGroups.exists_orthogonalProductSphericalMultiplicityEquiv_all_of_preimage
  - Langlands.RealCoveringGroups.exists_orthogonalProductSphericalDescend_of_matrix
  - Langlands.RealCoveringGroups.exists_orthogonalProductSphericalDescend_of_preimage
verification:
  alignment: pending
---

# Split diagonal directions in compact orthogonal products

Let $J,T$ be finite sets, and let $e\colon J\hookrightarrow T$. For
$t\in\mathbb R^J$ write $D_t$ for the $T$-by-$J$ matrix with column
$j$ equal to $t_j e_{e(j)}$, where $e_i$ is the $i$th coordinate
vector. The group $\operatorname{SO}(T)\times\operatorname{SO}(J)$
acts on rectangular matrices by $(P,Q)D=PDQ^{\mathsf T}$. Write $N$
for the stabilizer of the subspace formed by the $D_t$ and $M$ for
its pointwise stabilizer.

**Proposition.** A pair $(P,Q)$ belongs to $N$ if and only if there
exist a permutation $\sigma$ of $J$ and signs $d_j,c_j\in\{1,-1\}$
such that
$$
P e_{e(j)}=d_j e_{e(\sigma(j))},\qquad Q e_j=c_j e_{\sigma(j)}
\qquad(j\in J).
$$
Under these conditions the action on split coordinates carries
$e_j$ to $d_jc_j e_{\sigma(j)}$. Thus $M$ consists of the pairs
for which $\sigma=1$ and $d_j=c_j$ for all $j$.

**Proof.** The image of $D_{e_j}$ is the outer product of
$P e_{e(j)}$ and $Qe_j$. Both columns have norm one. A nonzero
rank-one matrix among the $D_t$ has exactly one nonzero
coordinate $t_i$, because the nonzero columns of $D_t$ are
linearly independent. Hence each of the two columns of the
outer product is a signed coordinate vector and the two
indices coincide under $e$. Orthogonality of the columns of
$Q$ makes the resulting map $\sigma$ injective and therefore
bijective. The converse and action formula follow by applying
the pair to each $D_{e_j}$. The condition for the action to
be the identity gives the formula for $M$. $\square$

**Corollary.** Suppose $J\ne\varnothing$. If $e$ is the identity,
then $N/M$ is the even signed permutation group on $J$. If
$T=\{*\}\sqcup J$ and $e$ is the inclusion, then $N/M$ is the
full signed permutation group on $J$, and $M$ fixes the additional
coordinate line pointwise.

**Proof.** When $e$ is the identity, the determinants of $P$ and
$Q$ imply $\prod_j d_j=\prod_j c_j=\operatorname{sgn}(\sigma)$.
Their products therefore give even signs. Conversely choose
one determinant-one signed representative of $\sigma$ and
multiply its columns by the prescribed even signs to obtain
the other representative. In the case with an additional
coordinate, the prescribed signs can have arbitrary parity.
Choose $Q$ of determinant one, select the columns of the
shared block of $P$ to give the prescribed products, and
choose the sign on the additional line to make $\det P=1$.
For an element of $M$, the shared block of $P$ equals $Q$.
Orthogonality preserves the additional line, and the
determinant-one condition forces its sign to be $1$.
In both cases the quotient assertion follows from the kernel
description in the proposition. $\square$

**Corollary.** When $e$ is the identity, exchanging the two orthogonal factors defines an involutive automorphism of $N$ that induces the identity on $N/M$.

**Proof.** In the signed column description, factor exchange preserves the common permutation $\sigma$ and replaces $(d_j,c_j)$ by $(c_j,d_j)$. The products $d_jc_j$ giving the Weyl action are unchanged. $\square$

**Lemma.** The block-diagonal map $(P,Q)\mapsto\operatorname{diag}(P,Q)$ is injective.

**Proof.** The two diagonal blocks recover $P$ and $Q$. $\square$

**Proposition.** Let $K_0$ be a connected real Lie group and let a
smooth matrix homomorphism of $K_0$ preserve the signature form on
$\mathbb R^T\oplus\mathbb R^J$ and the Euclidean form. This homomorphism
is the composite of a smooth homomorphism to
$\operatorname{SO}(T)\times\operatorname{SO}(J)$ and the block-diagonal
map.

**Proof.** Preservation of both forms implies commutation with the
signature matrix. Its two eigenspaces are therefore preserved, and
the two diagonal blocks are orthogonal. Each determinant is a
continuous map to $\{1,-1\}$, hence is constantly one on $K_0$.
Extracting the two diagonal blocks respects multiplication, and the
product Cayley charts give smoothness from the smooth matrix entries.
$\square$

**Corollary.** Let $K_0$ be finite-dimensional and Hausdorff in the
preceding proposition. If the original matrix differential is injective
and its image contains every block-diagonal skew-symmetric matrix,
then the homomorphism to $\operatorname{SO}(T)\times\operatorname{SO}(J)$
is a surjective local diffeomorphism with central kernel.

**Proof.** The chain rule expresses the original matrix differential
as the block sum of the differentials of the two factor inclusions
applied to the differential of the projected homomorphism. In the
Cayley coordinates at the identity the factor inclusions have
differential twice the inclusion of the skew matrices. The block sum
is injective and has image equal to the space of block-diagonal
skew matrices. The two assumptions therefore give bijectivity of the
differential of the projected homomorphism. The inverse function
theorem makes it a local diffeomorphism, and its image is an open
subgroup of the connected target. Surjectivity follows. A surjective
local diffeomorphism of Lie groups is a covering homomorphism, and
the kernel is central since the source is connected. $\square$

**Proposition.** Let $G$ be a group, let $A\leq G$, and let $f$ be a homomorphism from $G$ to the invertible real matrices on $T\sqcup J$. Suppose $\ker f\subseteq A$ and that $f(A)$ is the paired Cartan set of matrices. If $f(g)=\operatorname{diag}(P,Q)$ with $(P,Q)\in\operatorname{SO}(T)\times\operatorname{SO}(J)$, then $g$ normalizes $A$ if and only if $(P,Q)\in N$.

**Proof.** The equality $f^{-1}(f(A))=A$ follows from the kernel condition. The image of conjugation by $g$ is conjugation by $\operatorname{diag}(P,Q)$, whose inverse is its transpose. By the matrix preservation criterion, this conjugation preserves $f(A)$ in both directions precisely when $(P,Q)$ belongs to $N$. Taking preimages proves the equivalence. $\square$

**Proposition.** The same normalizer criterion holds if $A$ is the
inverse image of the paired Cartan set and the upper-right blocks of
the matrices $f(a)$ for $a\in A$ exhaust the paired diagonal directions.
Under the corresponding hypotheses on the compact projection, its
restriction to the normalizer is surjective and the inverse image of
$\ker w$ is the compact Cartan intersection.

**Proof.** If $g$ normalizes $A$, conjugation by $\operatorname{diag}(P,Q)$
sends the image of $A$ to itself. On the upper-right blocks it follows
that $P D_b Q^{\mathsf T}$ is a paired diagonal direction for every
$b\in\mathbb R^J$, so $(P,Q)\in N$. Conversely, membership in $N$
implies that conjugation by the block matrix preserves the paired
Cartan set, and the same holds for its inverse. The inverse image
description gives normalization of $A$. The surjectivity of the compact
projection now gives surjectivity on normalizers. The stated kernel
follows from the inverse image description of $A$. $\square$

**Corollary.** In the setting of the proposition, let $K_0\leq G$ and suppose that $f|_{K_0}$ is the composite of a surjection $c\colon K_0\to\operatorname{SO}(T)\times\operatorname{SO}(J)$ and the block-diagonal map. Let $w\colon N\to W_0$ be a homomorphism with kernel consisting of the elements whose block matrices belong to the paired Cartan. Then $c$ maps $N_{K_0}(A)$ onto $N$ and maps $K_0\cap A$ onto $\ker w$. If $w$ is surjective, then
$$
N_{K_0}(A)/(K_0\cap A)\simeq W_0,
\qquad [g]\longmapsto w(c(g)).
$$

**Proof.** The proposition implies that $c$ maps $N_{K_0}(A)$ onto $N$. By the description of $\ker w$ and the equality $f^{-1}(f(A))=A$, the inverse image of $\ker w$ under this restriction is $K_0\cap A$. Surjectivity of the restriction therefore gives $c(K_0\cap A)=\ker w$. If $w$ is surjective, the first isomorphism theorem applied to the composite gives the stated map. $\square$

**Corollary.** Under either set of matrix hypotheses above,
restriction of $c$ induces an isomorphism
$$
N_{K_0}(A)/(K_0\cap A)\simeq N/\ker w.
$$
For any complex representation $\rho$ of the orthogonal product,
this isomorphism identifies the spherical multiplicity of $\rho\circ c$
with the pullback of $\operatorname{Hom}_{\ker w}(\rho,\mathbb C)$.

**Proof.** The restriction of $c$ to $N_{K_0}(A)$ is surjective. The
inverse image of $\ker w$ is $K_0\cap A$, so it induces the indicated
quotient isomorphism. Its restriction to $K_0\cap A$ is onto $\ker w$.
A linear functional on the space of $\rho$ is therefore invariant
under $K_0\cap A$ for the pulled-back action precisely when it is
invariant under $\ker w$. The normalizer actions correspond because
each representative acts by inverse translation through its image
under $c$. $\square$

**Corollary.** Under either set of matrix hypotheses, suppose further that $c$ is a local diffeomorphism of
Lie groups with central kernel. Let $\tau$ be a smooth irreducible compact
representation with a nonzero vector fixed by $K_0\cap A$. Then $\tau$
is the pullback of a smooth irreducible representation of the orthogonal
product. A spectral level bound on a family of generators is preserved on
its differential image, and the quotient isomorphism identifies the
full spherical multiplicities.

**Proof.** The matrix equation implies that $\ker c$ lies in $K_0\cap A$.
By centrality, the space of vectors fixed by $\ker c$ is a nonzero
$K_0$-subrepresentation, so it is the whole representation. The
representation therefore descends along $c$. Surjectivity preserves
irreducibility, and a local inverse gives smoothness of the descended
action. The differential of the pullback gives the level equality. The
preceding corollary identifies the multiplicities. $\square$

**Proposition.** In the case $T=\{*\}\sqcup J$, let $(\varepsilon,\sigma)$
be the Weyl image of $(P,Q)\in N$. Then
$$
P=\operatorname{diag}\!\left(\prod_{j\in J}\varepsilon_j,\,
          Q\operatorname{diag}(\varepsilon_{\sigma(j)})_{j\in J}\right).
$$

**Proof.** The shared column signs satisfy
$d_jc_j=\varepsilon_{\sigma(j)}$. Since $c_j^2=1$, the shared block of $P$
is $Q\operatorname{diag}(\varepsilon_{\sigma(j)})_{j\in J}$.
Orthogonality preserves the remaining coordinate line. Taking determinants
and using $\det Q=1$ shows that the scalar on this line is
$(\prod_j\varepsilon_{\sigma(j)})^{-1}=\prod_j\varepsilon_j$.
$\square$

**Proposition.** In equal exterior degrees, a pair of signed
permutations with the same underlying permutation acts on the
diagonal coordinate wedge tensors by the signed subset action.

**Proof.** Let $S\subseteq J$ have cardinality $k$. The image
of $e_S\otimes e_S$ is a multiple of
$e_{\sigma S}\otimes e_{\sigma S}$. The two exterior factors
have the same sign from reordering $\sigma S$, and the square
of that sign is one. The remaining coefficient is
$\prod_{j\in S}d_jc_j$. $\square$

For real tuples $a,b\in\mathbb R^J$ satisfying
$a_j^2-b_j^2=1$, define $H(a,b)$ to act on the plane of paired
coordinates $(e(j),j)$ by the matrix
$\left(\begin{smallmatrix}a_j&b_j\\ b_j&a_j\end{smallmatrix}\right)$
and as the identity on the remaining positive coordinates.
The upper-right block of $H(a,b)$ is $D_b$.
The lower-left block is $D_b^{\mathsf T}$. The lower-right block
is $\operatorname{diag}(a)$, and the upper-left diagonal has
entry $a_j$ at $e(j)$ and entry $1$ off the image of $e$.

**Proposition.** The exponential of the matrix with zero diagonal
blocks and off-diagonal blocks $tD_x$ and $tD_x^{\mathsf T}$ is
$H((\cosh(tx_j))_j,(\sinh(tx_j))_j)$. The upper-right blocks of
these exponentials exhaust the matrices $D_b$.

**Proof.** The hyperbolic addition formulas give the one-parameter
law on each paired plane, and the remaining coordinates are fixed.
At zero the derivative has off-diagonal blocks $D_x$ and
$D_x^{\mathsf T}$ and zero diagonal blocks. A differentiable
one-parameter subgroup of the invertible matrices equals the matrix
exponential of its derivative at zero scaled by the parameter.
For a prescribed tuple $b$, take $x_j=\operatorname{arsinh}(b_j)$
and $t=1$. $\square$

**Corollary.** Let $f$ be a smooth matrix homomorphism of a real Lie
group. Suppose its differential maps a given Lie subalgebra onto the
paired split directions, and let $A$ be a subgroup containing the
exponentials of that subalgebra. The upper-right blocks in $f(A)$
exhaust the paired diagonal directions.

**Proof.** For every paired infinitesimal direction choose a preimage
in the given Lie subalgebra. Naturality of the Lie group exponential
maps its exponential to the matrix exponential in the proposition.
The upper-right blocks of these matrix exponentials exhaust the
required directions. $\square$

**Proposition.** Suppose that $T\setminus e(J)$ has at most one
element. In the determinant-one isometry group for the signature
matrix $\operatorname{diag}(1_T,-1_J)$, the common centralizer of
the matrices with zero diagonal blocks and off-diagonal blocks
$D_x,D_x^{\mathsf T}$ for $x\in\mathbb R^J$ is the paired Cartan.

**Proof.** For each $j\in J$, take $x$ supported at $j$ with value
one. Its matrix interchanges the two basis vectors of the paired
plane and is zero on the other coordinate vectors. Commutation
preserves the plane and its coordinate complement. On the plane,
commutation forces the two diagonal entries to agree and the two
off-diagonal entries to agree. Form preservation gives
$a_j^2-b_j^2=1$. Each plane therefore contributes determinant one.
The determinant condition on the whole matrix gives the identity
on the unpaired summand, whose dimension is at most one.
Conversely, the matrix $H(a,b)$ commutes with each split direction
on every paired plane and on the unpaired summand. $\square$

**Corollary.** Let $f$ be a smooth homomorphism from a real Lie group
$G$ to the determinant-one isometry group of the preceding proposition.
Suppose the differential of $f$ is injective and maps a Lie subalgebra
$\mathfrak a$ onto the paired split directions. If $A$ is the
centralizer of $\exp_G(\mathfrak a)$, then $A$ is the inverse image
under $f$ of the paired Cartan. The upper-right blocks in $f(A)$
exhaust the paired diagonal directions.

**Proof.** Fixation of $\mathfrak a$ under the adjoint action is
equivalent to centralization of $\exp_G(\mathfrak a)$, by naturality
of the exponential and differentiation of each one-parameter subgroup.
The differential of $f$ intertwines the adjoint action with matrix
conjugation. Its injectivity and its image on $\mathfrak a$ reduce the
criterion to the preceding proposition. The matrix formula for the
exponential gives membership of $\exp_G(\mathfrak a)$ in $A$ by this
inverse image description, and its upper-right blocks give the last
assertion. $\square$

**Proposition.** A compact block pair $(P,Q)$ carries the set of these
matrices into itself by conjugation if and only if $(P,Q)\in N$.
For a pair in $N$, this conjugation fixes every such matrix if and
only if $(P,Q)\in M$.

**Proof.** Every $b$ occurs as an upper-right block by taking
$a_j=\sqrt{1+b_j^2}$. On that block compact conjugation acts by
$D_b\mapsto PD_bQ^{\mathsf T}$. Preservation of the matrices
therefore implies preservation of the split directions, and
pointwise fixation implies membership in $M$. For a pair in $N$,
its shared columns carry each paired plane to the corresponding
permuted plane. There the new diagonal parameter is
$a_{\sigma^{-1}(j)}$ and the new off-diagonal parameter is
$d_{\sigma^{-1}(j)}c_{\sigma^{-1}(j)}b_{\sigma^{-1}(j)}$. These
parameters satisfy the same quadratic condition. For a pair in
$M$ the permutation is the identity and all the sign products
are one. $\square$

**Corollary.** For either the equal orthogonal product or the
product with one additional positive coordinate, the compact
intersection with the paired Cartan matrices is the kernel $M$.

**Proof.** In a compact block matrix the upper-right block is
zero. In the paired Cartan this forces every $b_j=0$, since the
$(e(j),j)$ entry of that block is $b_j$. Thus $a_j^2=1$ on every
pair and the compact factors have the same signs on the paired
coordinates. This gives the pointwise stabilizer condition.
Conversely, in equal signature an element of $M$ has these
matching signs on all coordinates. With one additional coordinate,
the determinant-one condition forces its sign to be one. Both
matrices therefore have the required paired Cartan blocks.
$\square$

The Weyl quotient isomorphism is given on a coset by projecting its
representative to the standard compact normalizer and taking the
corresponding coset. Thus one isomorphism identifies the spherical
multiplicities for every complex coefficient space. The comparison
uses the whole space of invariant functionals.

**Proposition.** In the split odd orthogonal Lie algebra, the change
from hyperbolic coordinates to signature coordinates sends a split
diagonal with paired entries $x_j,-x_j$ to the infinitesimal paired
matrix with off-diagonal entries $-x_j$. It sends the hyperbolic pair
interchange involution to negative transpose.

**Proof.** On each hyperbolic plane, the change of basis has columns
$(1,1)^{mathsf T}$ and $(-1,1)^{mathsf T}$. Conjugating
$operatorname{diag}(x_j,-x_j)$ gives the claimed paired entries. The
unpaired direction is fixed by the change of basis and has diagonal
entry zero. The interchange of the hyperbolic coordinates becomes the
signature operator, so the induced involution is conjugation by that
operator. If $Y$ is skew adjoint for the signature form with matrix
$S$, then $S Y S=-Y^{mathsf T}$ because $S^2=1$. $\square$

**Proposition.** Let $G$ be a connected finite-dimensional real Lie
group and let $d$ be a Lie isomorphism from its Lie algebra to the
algebra of matrices skew adjoint for a nondegenerate real matrix form
$B$. There exists a connected Lie group $G'$ and a covering
homomorphism $p:G'\to G$ such that $d\circ dp$ is the differential of a
smooth determinant-one representation $f$ of $G'$ preserving $B$.

**Proof.** Integrate the graph of $d$ in the product of $G$ with the
general linear group. Its first projection is a covering homomorphism.
Its second projection has differential $d\circ dp$, which is skew
adjoint for $B$. Exponentiating the skew-adjoint identity shows that
the image of each exponential preserves $B$. Its determinant is one
because it is the square of the determinant of the image of the half
exponential. Exponentials generate the connected group.
$\square$

**Proposition.** Assume that $B$ is diagonal and nondegenerate in
dimension at least three. In the connected graph of the preceding
proposition the source covering has a finite central kernel. Its
matrix projection maps that kernel injectively into ${1,-1}$.
In odd dimension this kernel is trivial, so the source group itself
admits the matrix realization with the prescribed differential.

**Proof.** The kernel is central because the covering group is
connected. Its adjoint action on the Lie algebra of the graph is
trivial by equivariance of the differential of the first projection.
The differential of the second projection is surjective onto the
skew-adjoint Lie algebra. Hence the matrix of any kernel element
commutes with that algebra.

Write $s_i=B_{ii}$. The matrix $s_kE_{ik}-s_iE_{ki}$ is skew adjoint,
where $E_{ik}$ has its only nonzero entry at $(i,k)$, of value one.
For $i\ne j$, take $k$ distinct from $i$ and $j$. Commutation with
$s_kE_{jk}-s_jE_{kj}$ forces the $(i,j)$ entry to vanish by comparison
at $(i,k)$. Comparing the $(i,k)$ entries in commutation with
$s_kE_{ik}-s_iE_{ki}$ then forces all diagonal entries equal.
Preservation of $B$ makes the scalar equal to $1$ or $-1$.
The pair of projections is injective, so the second projection
is injective on the kernel of the first. The determinant condition
excludes $-1$ in odd dimension. In that case the first projection
is a bijective local diffeomorphism, and composition with its smooth
inverse gives the asserted realization. $\square$

**Proposition.** Let $A$ be the inverse image of the original split
torus of real points under a smooth homomorphism $p$ with finite kernel
and bijective Lie differential. Suppose that the orthogonal matrix
differential is the prescribed Lie isomorphism composed with $dp$,
and that the original split Cartan is identified with the entire space
of paired infinitesimal directions. Then $A$ is the inverse image of
the paired Cartan matrices, and its upper-right blocks exhaust the
paired diagonal directions.

**Proof.** Pull the original split Lie Cartan back along $dp$.
The image of its exponential subgroup is the exponential subgroup
of the original Cartan. The centralizer of the latter is the original
split torus. The centralizer comparison for connected subgroups
under a finite-kernel homomorphism therefore identifies $A$
with the centralizer of the pulled-back Lie Cartan exponentials.
The matrix Cartan comparison gives both conclusions. $\square$

If an injective homomorphism $j$ presents the compact group as a
subgroup of the source, use the group isomorphism from its source to
$operatorname{im}(j)$ to transport the compact projection. The quotient
map on the actual normalizer quotient is then given on a representative
$j(k)$ by the coset of the projection of $k$.

For the original type $B$ realization of positive rank, take the
original split torus inside the real identity component and the image of
the original compact identity component. The compact projection onto the
two special orthogonal factors transports the resulting normalizer
quotient to the signed permutation group. If an original compact element
$k$ represents a coset and projects to the standard normalizer element
$n$, the isomorphism sends its coset to the signed action of $n$ on the
paired split coordinates. This uses the same realization for the split
torus and for the compact projection.

**Corollary.** Suppose that conjugation by a compact block matrix
acts on the Lie Cartan of paired split directions by a linear map
$R$ in the chosen coordinates. Then the element belongs to the
compact split normalizer and its signed Weyl action is $R$.

**Proof.** The upper-right block of the conjugation identity
gives the action on the rectangular paired diagonals. Its value
at each pair of distinct coordinates off the paired diagonal is
zero. The signed-column criterion gives membership in the compact
split normalizer. The signed Weyl action is characterized by its
values on these rectangular matrices, so it equals $R$.
$\square$
