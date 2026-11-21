---
id: unitary_shimura.type_a_positive_determinant
title: Positive determinant and the real special linear group
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.special_linear_cofactor_chart
- unitary_shimura.type_a_compact_weyl
- unitary_shimura.special_orthogonal_cayley_chart
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAPositiveDeterminant
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASpecialLinearRetraction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGeneralLinearOrthogonal
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeADeterminantKernelAtlas
  declarations:
  - Langlands.RealCoveringGroups.positiveScalarSpecialLinearEquiv
  - Langlands.RealCoveringGroups.positiveScalarSpecialLinearEquiv_matrix
  - Langlands.RealCoveringGroups.positiveScalarSpecialLinearEquiv_one
  - Langlands.RealCoveringGroups.typeAOrthogonalDeterminantRepresentative
  - Langlands.RealCoveringGroups.typeAOrthogonalDeterminantRepresentative_orthogonal
  - Langlands.RealCoveringGroups.typeAOrthogonalDeterminantRepresentative_det
  - Langlands.RealCoveringGroups.typeAOrthogonalDeterminantRepresentative_mul_mem_glpos
  - Langlands.RealCoveringGroups.typeASpecialLinearRetraction
  - Langlands.RealCoveringGroups.contMDiff_typeASpecialLinearRetraction
  - Langlands.RealCoveringGroups.typeASpecialLinearRetraction_toGL
  - Langlands.RealCoveringGroups.exists_typeASpecialLinearRetraction_diagonal_factor
  - Langlands.RealCoveringGroups.typeASpecialLinearRetraction_mem_specialOrthogonal
  - Langlands.RealCoveringGroups.typeAOrthogonalToGeneralLinear
  - Langlands.RealCoveringGroups.typeAGeneralLinearOrthogonalSubgroup
  - Langlands.RealCoveringGroups.mem_typeAGeneralLinearOrthogonalSubgroup
  - Langlands.RealCoveringGroups.typeASpecialOrthogonalToDeterminantKernel
  - Langlands.RealCoveringGroups.typeASpecialOrthogonalToDeterminantKernel_surjective
  - Langlands.RealCoveringGroups.finiteIndex_typeAOrthogonalDeterminantKernel
  - Langlands.RealCoveringGroups.typeASpecialOrthogonalEquivDeterminantKernel
  - Langlands.RealCoveringGroups.typeASpecialOrthogonalHomeomorphDeterminantKernel
  - Langlands.RealCoveringGroups.typeADeterminantKernelChartedSpace
  - Langlands.RealCoveringGroups.contMDiff_typeADeterminantKernel_to_specialOrthogonal
  - Langlands.RealCoveringGroups.compactSpace_typeADeterminantKernel
  - Langlands.RealCoveringGroups.isOpen_typeAOrthogonalDeterminantKernel
  - Langlands.RealCoveringGroups.compactSpace_typeAGeneralLinearOrthogonalSubgroup
  - Langlands.RealCoveringGroups.exists_typeAOrthogonalSmooth_specialOrthogonalFactor
  - Langlands.RealCoveringGroups.typeAOrthogonalReflection
  - Langlands.RealCoveringGroups.typeAOrthogonal_mem_kernel_or_translate
  - Langlands.RealCoveringGroups.typeAOrthogonalChartedSpace
  - Langlands.RealCoveringGroups.contMDiff_typeAOrthogonal_subtype
verification:
  alignment: pending
---

# Positive determinant and the real special linear group

**Proposition.** Let $n$ be a positive integer and write
$\operatorname{GL}^{+}(n,\mathbb R)$ for the subgroup of real invertible
matrices of positive determinant. The map
$$
\mathbb R_{>0}\times\operatorname{SL}(n,\mathbb R)
   \longrightarrow \operatorname{GL}^{+}(n,\mathbb R),\qquad
(r,S)\longmapsto rS
$$
is a group isomorphism. Its restriction to the second factor is the
standard inclusion of $\operatorname{SL}(n,\mathbb R)$.

**Proof.** Scalar matrices are central, so the map is a homomorphism.
The determinant of $rS$ is $r^n$. For every $g\in\operatorname{GL}^{+}(n,\mathbb R)$,
the equation $r^n=\det g$ has a unique positive solution
$r=(\det g)^{1/n}$. Then $S=r^{-1}g$ has determinant one, and the
uniqueness of $r$ also implies the uniqueness of $S$. Setting $r=1$
gives the stated restriction. $\square$

**Proposition.** For each coordinate $j$ let $r_j$ be the diagonal matrix
with entry $-1$ at $j$ and all other entries $1$. Then $r_j$ is
orthogonal, $\det r_j=-1$, and $r_jg$ has positive determinant if and
only if $g$ has negative determinant.

**Proof.** The squares of the diagonal entries are all $1$, so
$r_jr_j^{\mathsf T}=1$. The product of the diagonal entries is $-1$,
and multiplicativity gives $\det(r_jg)=-\det g$. $\square$

**Proposition.** Fix a coordinate $j$. For each invertible real matrix
$g$ write $c(g)=|\det g|^{1/n}$, and let $e_j(g)$ be the identity
or $r_j$ according as $\det g$ is positive or negative. Then
$$
u_j(g)=c(g)^{-1}e_j(g)g
$$
is a smooth map into $\operatorname{SL}(n,\mathbb R)$ and
$u_j(S)=S$ for every $S\in\operatorname{SL}(n,\mathbb R)$.

**Proof.** The determinant of $e_j(g)g$ is $|\det g|$. Multiplication
by $c(g)^{-1}$ therefore gives determinant one. The factor $e_j(g)$
is locally constant, and $c(g)=\exp(n^{-1}\log|\det g|)$ is smooth
on the open set of invertible matrices. Thus the entries of $u_j$ are
smooth, which implies smoothness for the cofactor atlas. For $S$ of
determinant one the two factors are both the identity. $\square$

**Corollary.** For every invertible $g$, there is an invertible
diagonal matrix $d$ whose diagonal entries all have absolute value
$c(g)$ and such that $g=d\,u_j(g)$. If $g$ is orthogonal, then
$u_j(g)$ is special orthogonal.

**Proof.** Take $d=c(g)e_j(g)^{-1}$. If $g$ is orthogonal, then
$|\det g|=1$ and hence $c(g)=1$. Both $e_j(g)$ and $g$ are orthogonal,
so their product is orthogonal. The proposition gives determinant one.
$\square$

**Proposition.** The orthogonal group embeds into the general linear
group by taking the inverse of an orthogonal matrix to be its transpose.
In the orthogonal group the kernel of the determinant homomorphism
is the image of the special orthogonal group under its standard
inclusion. The kernel has finite index.

**Proof.** The determinant of an orthogonal matrix satisfies $d^2=1$,
since the determinant is preserved by transpose. Hence the determinant
image is contained in $\{1,-1\}$. The description of the kernel follows
from the definition of the special orthogonal group. $\square$

**Proposition.** The inclusion of $\operatorname{SO}(n)$ identifies it
homeomorphically with the determinant kernel in the orthogonal subgroup
of the general linear group. The kernel is compact. For the pullback
of the Cayley atlas under the inverse identification, the inverse
identification is smooth.

**Proof.** Both the inclusion and its inverse are continuous in the matrix
entries. For the inclusion into invertible matrices, the inverse-matrix
entries are those of the transpose, so these are continuous as well.
Compactness follows from that of $\operatorname{SO}(n)$. In the pullback
atlas the inverse identification agrees in coordinates with the identity.
$\square$

**Corollary.** The determinant kernel is open in $\operatorname O(n)$.
For $n\geq 1$, the orthogonal subgroup of $\operatorname{GL}(n,\mathbb R)$
is compact.

**Proof.** The kernel is closed by continuity of the determinant and is
open by finite index. A diagonal reflection has determinant $-1$ and
identifies the determinant-minus-one coset with the kernel by left
translation. The orthogonal group is the union of these two compact
subsets. $\square$

**Proposition.** Translating each open determinant coset to the
determinant kernel defines an atlas on the orthogonal subgroup in which
the translation to the kernel and the inclusion into the general
linear group are smooth.

**Proof.** Use the identity translation on the determinant-one coset
and translation by the inverse of the chosen reflection on the other
coset. Each translation is a homeomorphism onto the kernel. Thus the
common map to the kernel is a local homeomorphism and pulls back the
Cayley atlas. In each coset the inclusion into the general linear group
is given by this map, followed by the kernel inclusion and left
translation by the coset representative. The kernel inclusion is smooth
because the Cayley parametrization has smooth matrix entries and the
invertible matrices form an open subset of matrix space. $\square$
