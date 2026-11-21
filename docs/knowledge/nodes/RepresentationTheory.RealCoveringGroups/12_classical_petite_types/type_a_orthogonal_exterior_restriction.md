---
id: unitary_shimura.type_a_orthogonal_exterior_restriction
title: Restriction of the orthogonal exterior tensor orbits
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_positive_determinant
- unitary_shimura.exterior_tensor_smooth
- unitary_shimura.exterior_tensor_compact_orbit
- unitary_shimura.exterior_tensor_orbit_deletion
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalExteriorRestriction
  declarations:
  - Langlands.RealCoveringGroups.typeAOrthogonalExteriorTensorRepresentation
  - Langlands.RealCoveringGroups.typeAOrthogonalExteriorTensor_apply_specialOrthogonal
  - Langlands.RealCoveringGroups.typeAOrthogonalExteriorTensor_map_connectedOrbit
  - Langlands.RealCoveringGroups.typeAOrthogonalExteriorOrbitSpan_eq_sup
  - Langlands.RealCoveringGroups.typeAOrthogonalReflection_exteriorTensor_pair
  - Langlands.RealCoveringGroups.typeAOrthogonalExteriorOrbitSpan_eq_of_lt
  - Langlands.RealCoveringGroups.typeAOrthogonalExteriorOrbitSpan_pair_eq_sup
  - Langlands.RealCoveringGroups.typeAOrthogonalExteriorOrbitSpan_le_comap_subsetDeletion
verification:
  alignment: pending
---

# Restriction of the orthogonal exterior tensor orbits

Let $E=\mathbb C^n$ with its standard coordinates. For a positive
integer $k\leq n$, let the orthogonal group act on
$\bigwedge^k E\otimes\bigwedge^k E$ through the complex coordinate
representation. For a tensor $x$, write $C(x)$ for the span of its
special orthogonal orbit.

**Proposition.** Let $r$ be reflection in a coordinate. The exterior
tensor action restricts to the ordinary special orthogonal action.
For every orthogonal element $g$, one has $gC(x)=C(gx)$, since
conjugation by $g$ permutes the elements of the special orthogonal group.
The span of the orthogonal orbit of $x$ is $C(x)+C(rx)$.

**Proof.** The two actions are obtained from the same matrices.
The determinant-one subgroup is normal of index two, with
representatives $1$ and $r$. Thus the orthogonal orbit is the union
of the two special orthogonal orbits in the statement. Taking spans
gives the equality. $\square$

**Proposition.** Suppose $x=u\otimes u$ with
$$u=\bigwedge_{a=1}^k(e_{p_a}+c_a e_{q_a}),$$
where the $2k$ coordinates are distinct. Reflection in a coordinate
different from every $p_a$ replaces $c_a$ by $-c_a$ if that coordinate
equals $q_a$, and leaves the other coefficients unchanged. In
particular, a reflection outside the $2k$ coordinates fixes $x$.

**Proof.** Apply the reflection to each factor in the exterior
product and then to both factors in its tensor square. $\square$

**Corollary.** If $2k<n$, the orthogonal orbit span of $x$ is $C(x)$.
In any degree, fixing an index $a$ gives the description
$C(x)+C(x_a)$, where $x_a$ is the square of the exterior product with
the $a$th coefficient negated.

**Proof.** If $2k<n$, choose a coordinate outside the pairs and use
its reflection. For the second assertion, choose reflection in $q_a$.
The preceding two propositions give the asserted spans. $\square$

**Corollary.** If $c_a^2=-1$ for every $a$, diagonal projection sends
the orthogonal orbit span of $x$ into the degree-$k$ deletion kernel.

**Proof.** Negating any coefficient preserves its square. For any
fixed index $a$, both $C(x)$ and $C(x_a)$ therefore have diagonal
image in the kernel by the [[node:unitary_shimura.exterior_tensor_orbit_deletion|isotropic orbit calculation]].
Linearity and the preceding corollary give the inclusion. $\square$
