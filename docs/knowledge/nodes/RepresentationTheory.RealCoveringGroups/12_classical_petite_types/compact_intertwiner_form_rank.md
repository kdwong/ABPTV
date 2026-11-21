---
id: unitary_shimura.compact_intertwiner_form_rank
title: The rank of the compact multiplicity form of an intertwiner
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.smooth_locally_finite_intertwiner_lifting
- unitary_shimura.type_a_parabolic_coordinate_interchanges
- unitary_shimura.hermitian_positivity_constant_rank
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactIntertwinerFormRank
  declarations:
  - Langlands.RealCoveringGroups.rank_matrix_of_positiveSesquilinear_comp
  - Langlands.RealCoveringGroups.rank_compactMultiplicityPairing_eq_finrank_image
  - Langlands.RealCoveringGroups.posSemidef_compactMultiplicityPairing_of_continuous_of_interblock
verification:
  alignment: pending
---

# The rank of the compact multiplicity form of an intertwiner

**Proposition.** Let $K$ be a compact Lie group, $U$ a finite-dimensional
smooth complex representation, and $V$ a smooth locally finite complex
representation of $K$. Suppose $V$ has a positive definite Hermitian
form $B$ and that $W=\operatorname{Hom}_K(U,V)$ is finite-dimensional.
Let $T$ be a $K$-equivariant endomorphism of $V$. Choose bases
$(u_a)$ of $U$ and $(f_i)$ of $W$. The matrix
$$
A_{ij}=\sum_a B(f_i(u_a),T f_j(u_a))
$$
has rank $\dim\operatorname{Hom}_K(U,\operatorname{im}T)$.
If $T$ is self-adjoint for $B$, the matrix $A$ is Hermitian.

**Proof.** Put
$B_W(f,g)=\sum_a B(f(u_a),g(u_a))$. This form is positive
definite, since a nonzero linear map is nonzero on at least one basis
vector. The linear map $g\mapsto (B_W(f_i,g))_i$ is injective, since
the $f_i$ span $W$. Multiplication by $A$ in coordinates is the
composition of postcomposition by $T$ with this injective map. The
rank therefore equals the dimension of the range of postcomposition.
Equivariant lifting identifies that range with
$\operatorname{Hom}_K(U,\operatorname{im}T)$.
Hermitian symmetry and self-adjointness give
$A_{ij}=\overline{A_{ji}}$. $\square$

**Corollary.** Let $x$ range over a connected parameter space. With
the same compact representations and bases, suppose the operator
$T_x$ in the preceding proposition factors as $C_xD_xA_x$, where
postcomposition by $A_x$ is surjective and postcomposition by $C_x$
is injective on $W$. Assume $\operatorname{Hom}_K(U,\operatorname{im}D_x)$
has constant dimension. If the matrices of $B_W(f,T_xg)$ are continuous
in $x$ and the operators $T_x$ are self-adjoint, then positive
semidefiniteness at one point implies positive semidefiniteness at
every point.

**Proof.** The multiplicity comparison identifies the multiplicity
in the image of $T_x$ with that in the image of $D_x$. By the
proposition the matrices are Hermitian and have constant rank. Apply
the positivity theorem for continuous Hermitian matrices of constant
rank. $\square$
