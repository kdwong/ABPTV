---
id: unitary_shimura.type_a_matrix_diagonal_root_spaces
title: Root spaces and the upper triangular differential in type A
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_matrix_diagonal_cartan
- unitary_shimura.type_a_upper_triangular_lie_group
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAMatrixDiagonalRootSpaces
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAUpperTriangularRootDifferential
  declarations:
  - Langlands.RealCoveringGroups.mem_typeAMatrixDiagonal_genWeightSpace_iff
  - Langlands.RealCoveringGroups.typeAMatrixDiagonal_root_coordinates
  - Langlands.RealCoveringGroups.exists_typeAMatrixDiagonal_root_of_pair
  - Langlands.RealCoveringGroups.mem_typeAMatrixDiagonal_rootSpace_iff
  - Langlands.RealCoveringGroups.exists_typeAMatrixDiagonal_strictAnti
  - Langlands.RealCoveringGroups.typeAMatrixDiagonal_root_ne_zero_of_strictAnti
  - Langlands.RealCoveringGroups.isAddIndecomposable_typeAMatrixDiagonal_of_consecutive
  - Langlands.RealCoveringGroups.typeAMatrixUpperTriangular_eq_cartan_sup_positiveRoots
  - Langlands.RealCoveringGroups.typeAUpperTriangular_differential_eq_cartan_sup_positiveRoots
verification:
  alignment: pending
---

# Root spaces and the upper triangular differential in type A

Let $J$ be finite and let $D:\mathfrak g\to\mathfrak{gl}(\mathbb R^J)$
be a real Lie algebra isomorphism. Let $\mathfrak a$ be the inverse image
of the diagonal subalgebra. For $i,j\in J$ let $\chi_{ij}$ be the linear
form on $\mathfrak a$ given by
$\chi_{ij}(H)=D(H)_{ii}-D(H)_{jj}$.

**Proposition.** A vector $X\in\mathfrak g$ belongs to the generalized
weight space for $\chi:\mathfrak a\to\mathbb R$ if and only if
$\chi=\chi_{ij}$ at every position $(i,j)$ for which $D(X)_{ij}\ne0$.
The roots are exactly the forms $\chi_{ij}$ with $i\ne j$. For each
ordered pair of distinct coordinates the root space is
$D^{-1}(\mathbb R E_{ij})$.

**Proof.** The $(i,j)$ entry of the $m$th power of
$\operatorname{ad}(H)-\chi(H)$ applied to $D(X)$ in the transported
matrix coordinates is $(\chi_{ij}(H)-\chi(H))^m D(X)_{ij}$.
At a nonzero entry the vanishing of this expression forces
$\chi_{ij}(H)=\chi(H)$. Conversely, under the stated support condition
the first power vanishes for every $H$. The vector $D^{-1}(E_{ij})$
gives existence of $\chi_{ij}$, which is nonzero by evaluation on
$D^{-1}(E_{ii})$. Evaluating on $D^{-1}(E_{ii})$ and $D^{-1}(E_{jj})$
distinguishes $\chi_{ij}$ from every other ordered pair. The support
condition gives the asserted root space. $\square$

**Corollary.** Suppose $J$ is linearly ordered and $H_0\in\mathfrak a$
has strictly decreasing diagonal entries in that order. Then $H_0$
is regular. The inverse image of the upper triangular matrix subspace
is the sum of $\mathfrak a$ and the root spaces of positive value at
$H_0$. For the units Lie equivalence of the real general linear group,
this sum is the image of the differential of the original upper
triangular inclusion.

**Proof.** The strictly decreasing entries make
$\chi_{ij}(H_0)>0$ exactly when $i<j$. The matrix units of these root
spaces together with the diagonal matrix units span the upper triangular
matrices. The units comparison identifies this inverse image with the
original inclusion differential. $\square$

**Corollary.** For this positive system, $\chi_{ij}$ is a simple root
whenever $i$ is immediately followed by $j$ in the order on $J$.

**Proof.** Number the coordinates in increasing order, beginning with
zero. Take the diagonal matrix whose entries are the negatives of these
numbers. Every positive root evaluates to an integer at least one on
its inverse image under $D$, and $\chi_{ij}$ evaluates to one. The sum
of two positive roots evaluates to at least two. $\square$
