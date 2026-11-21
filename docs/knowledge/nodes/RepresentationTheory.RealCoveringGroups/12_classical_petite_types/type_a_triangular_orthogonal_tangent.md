---
id: unitary_shimura.type_a_triangular_orthogonal_tangent
title: The triangular and orthogonal tangent spaces span the general linear tangent space
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_upper_triangular_lie_group
- unitary_shimura.type_a_orthogonal_cayley_lie_group
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATriangularOrthogonalTangent
  declarations:
  - Langlands.RealCoveringGroups.surjective_typeATriangularOrthogonal_tangentSum
verification:
  alignment: pending
---

# The sum of the triangular and orthogonal tangent spaces

**Proposition.** Let $J$ be a nonempty finite linearly ordered set.
Give the upper triangular subgroup $B$ and the orthogonal subgroup $K$
of $G=\operatorname{GL}(\mathbb R^J)$ their units and Cayley atlases,
respectively. If $\iota_B$ and $\iota_K$ are the inclusions into $G$,
then the linear map
$$
T_1B\oplus T_1K\longrightarrow T_1G,\qquad
(X,Y)\longmapsto d(\iota_B)_1(X)+d(\iota_K)_1(Y)
$$
is surjective.

**Proof.** Choose smooth factors $b:G\to B$ and $k:G\to K$ satisfying
$b(g)k(g)=g$. Since $b(1)k(1)=1$, the maps
$b_0(g)=b(g)b(1)^{-1}$ and $k_0(g)=k(1)^{-1}k(g)$ also satisfy
$b_0(g)k_0(g)=g$ and both take the identity to the identity.
Differentiation at the identity gives
$$
d(\iota_B)_1\circ d(b_0)_1+d(\iota_K)_1\circ d(k_0)_1
=\operatorname{id}_{T_1G}.
$$
Thus $X\mapsto(d(b_0)_1(X),d(k_0)_1(X))$ is a right inverse of
the displayed map. $\square$
