---
id: unitary_shimura.type_a_upper_triangular_lie_group
title: The upper triangular Lie subgroup in type A
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_spherical_inducing_character
- unitary_shimura.type_a_triangular_orthogonal_factors
- unitary_shimura.type_a_orthogonal_cayley_lie_group
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAUpperTriangularLieGroup
  declarations:
  - Langlands.RealCoveringGroups.typeAUpperTriangularUnitsEquiv
  - Langlands.RealCoveringGroups.typeAUpperTriangularUnitsHomeomorph
  - Langlands.RealCoveringGroups.lieGroup_typeAUpperTriangular
  - Langlands.RealCoveringGroups.contMDiff_typeAUpperTriangular_subtype
  - Langlands.RealCoveringGroups.contMDiff_into_typeAUpperTriangular_iff
  - Langlands.RealCoveringGroups.exists_typeASmoothTriangularOrthogonalFactors
  - Langlands.RealCoveringGroups.typeAUpperTriangular_differential_mem_iff
verification:
  alignment: pending
---

# The upper triangular Lie subgroup in type A

**Proposition.** Let $J$ be a finite linearly ordered set, let $A$ be
the real subalgebra of upper triangular matrices on $\mathbb R^J$,
and let $B$ be the original upper triangular subgroup of
$\operatorname{GL}(\mathbb R^J)$. The identification $A^\times\to B$
by the same underlying matrix is an isomorphism of topological groups.
The units atlas gives $B$ a Lie group structure in which the original
inclusion $B\hookrightarrow\operatorname{GL}(\mathbb R^J)$ is smooth.

**Proof.** The same matrix and inverse determine each unit and its
image. An invertible upper triangular matrix has upper triangular
inverse, so the identification is bijective. Both directions are
continuous in the subspace topologies, as follows by taking the
matrix coordinates of the element and its inverse. The algebra $A$
is finite-dimensional, hence complete in the inherited norm. Pull
back the Lie group structure of its units. The original inclusion
is the map on units of the continuous linear algebra inclusion of
$A$ into the full matrix algebra and is therefore smooth. $\square$

**Proposition.** Let $X$ be a smooth real manifold. A map $f:X\to B$
is smooth if and only if its underlying matrix map is smooth.

**Proof.** The forward implication follows from smoothness of the
inclusion followed by evaluation in the matrix algebra. Choose a linear
retraction from the full matrix algebra onto $A$. The retraction is
continuous by finite dimensionality. Its composite with the underlying
matrix map of $f$ gives the same map with values in $A$. The units form
an open submanifold of $A$, so the latter map is smooth as a map to
$A^\times$. The pulled-back atlas gives smoothness of $f$. $\square$

**Corollary.** Suppose $J$ is nonempty and let $j\in J$. Equip the full
orthogonal group $K$ with the Cayley atlas defined using the reflection
in the $j$th coordinate. There exist smooth maps $b:G\to B$ and
$k:G\to K$, where $G=\operatorname{GL}(\mathbb R^J)$, such that
$b(g)k(g)=g$ for all $g\in G$.

**Proof.** The reverse Gram–Schmidt construction gives the two factors
with smooth underlying matrix maps. Apply the proposition to the upper
triangular factor and the orthogonal Cayley smoothness criterion to the
orthogonal factor. $\square$

**Proposition.** In the matrix coordinates of $T_1G$ obtained by
differentiating the units inclusion in the full matrix algebra,
the image of $d(B\hookrightarrow G)_1$ is precisely the space of
upper triangular matrices.

**Proof.** The inverse of the identification $A^\times\to B$ is a
diffeomorphism for the pulled-back atlas. It has invertible differential
at the identity. The inclusion of $B$ in $G$ is this diffeomorphism
followed by the map on units induced by the inclusion of matrix algebras.
In units tangent coordinates the differential of the latter map is the
linear inclusion of the triangular matrices in the full matrix algebra.
The chain rule gives the asserted image. $\square$
