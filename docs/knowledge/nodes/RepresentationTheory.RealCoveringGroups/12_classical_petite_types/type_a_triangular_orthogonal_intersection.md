---
id: unitary_shimura.type_a_triangular_orthogonal_intersection
title: Diagonal signs and plane rotations in the compact intersection
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_spherical_inducing_character
- unitary_shimura.type_a_positive_determinant
- unitary_shimura.type_a_compact_plane_rotation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATriangularOrthogonalIntersection
  declarations:
  - Langlands.RealCoveringGroups.mem_typeATriangularOrthogonalInf_iff
  - Langlands.RealCoveringGroups.finite_typeATriangularOrthogonalInf
  - Langlands.RealCoveringGroups.sq_typeATriangularOrthogonalInf
  - Langlands.RealCoveringGroups.typeAPlaneRotation_pi_mem_upperTriangular
  - Langlands.RealCoveringGroups.typeAPlaneRotation_mul_diagonalSign
verification:
  alignment: pending
---

# Diagonal signs and plane rotations in the compact intersection

**Proposition.** Let $J$ be a finite linearly ordered set. Let $B$ and
$K$ be the upper triangular and orthogonal subgroups, respectively,
of $\operatorname{GL}(\mathbb R^J)$. Then $B\cap K$ consists exactly
of the diagonal matrices with diagonal entries in $\{1,-1\}$. In
particular, it is finite and every element has square one.

**Proof.** An upper triangular matrix in $K$ has inverse equal to its
transpose. The inverse is upper triangular, so the original matrix
is diagonal. The equation $gg^{\mathsf T}=I$ is then equivalent to
each diagonal entry having square one. Conversely, a diagonal matrix
with this property is upper triangular and orthogonal. The diagonal
entries determine the matrix, so the intersection is finite. Each
matrix in the intersection has square one. $\square$

**Proposition.** For two distinct coordinates of $J$, let $r(t)\in K$
be the standard rotation of parameter $t$ on their plane, acting as
the identity on the remaining coordinates. Then $r(\pi)\in B\cap K$.
For every $d\in B\cap K$, one has $r(t)d=dr(t)$ for all $t$ if the two
specified diagonal entries of $d$ agree, and $r(t)d=dr(-t)$ for all
$t$ if the two entries differ.

**Proof.** At $\pi$ the plane block is $-I$, so the full matrix is
diagonal and orthogonal. On the plane, conjugation by the two diagonal
signs keeps each diagonal entry of the rotation matrix and multiplies
each off-diagonal entry by the product of the signs. This product is
$1$ when the signs agree and $-1$ when they differ. On the remaining
coordinates the rotation is the identity. $\square$
