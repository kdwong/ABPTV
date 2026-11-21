---
id: unitary_shimura.type_a_spherical_adjacent_intertwiner
title: Adjacent simple-root intertwining for the real general linear group
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_real_simple_root_lie_intertwiner
- unitary_shimura.type_a_original_level_two_intertwiner
- unitary_shimura.type_a_general_linear_root_family
- unitary_shimura.type_a_cartan_inducing_coordinates
- unitary_shimura.type_a_parameter_coordinate_reflection
- unitary_shimura.type_a_matrix_central_radical
- unitary_shimura.type_a_triangular_orthogonal_intersection
- unitary_shimura.type_a_triangular_orthogonal_tangent
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalAdjacentIntertwiner
  declarations:
  - Langlands.RealCoveringGroups.exists_typeASphericalAdjacentIntertwiner
verification:
  alignment: pending
---

# Adjacent simple-root intertwining for the real general linear group

**Proposition.** Let $J$ be a finite linearly ordered set, and let $i<j$
be consecutive coordinates. Let $I(\lambda)$ be the normalized scalar
principal series of $\mathrm{GL}(J,\mathbb R)$ induced from the upper
triangular subgroup by the parameter $\lambda\in\mathbb R^J$. If
$s=\lambda_i-\lambda_j>0$, there is a homomorphism of
$(\mathfrak{gl}(J,\mathbb C),\operatorname O(J))$-modules
from $I(\lambda)$ to $I(\lambda\circ(i\ j))$. Its restriction to the
orthogonal subgroup is
$$
(Tf)(u)=\int_0^\pi \sin(t)^{s-1} f(r_{ij}(t)u)\,dt,
$$
where $r_{ij}$ is the normalized rotation of the ordered plane
$(i,j)$. The map is nonzero on the spherical line. If $s\ne1$, it
induces a bijection on the multiplicity space of every finite-dimensional
smooth orthogonal representation on which the absolute values of the
rotation weights are at most two.

**Proof.** Choose a diagonal element with strictly decreasing entries.
Its positive roots are the upper triangular roots, and the root of
$(i,j)$ is simple. The actual rank-one block supplies the normalized
rotation. The finite intersection of the upper triangular and
orthogonal subgroups consists of the diagonal signs, which preserve or
reverse that rotation according to their two entries on the plane.
Thus the original simple-root integral applies. In the split logarithm
coordinates its reflected parameter is the transposition of $i$ and $j$.
The integral of the sine kernel is nonzero, and the compact integral
comparison gives the multiplicity assertion. $\square$
