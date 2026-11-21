---
id: unitary_shimura.type_a_parabolic_lie_group
title: The matrix Lie groups of the type A parabolic and Levi
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_parabolic_levi_retraction
- unitary_shimura.type_a_upper_triangular_lie_group
- unitary_shimura.type_a_triangular_orthogonal_tangent
- unitary_shimura.parabolic_compact_differential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAParabolicLieGroup
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAParabolicOrthogonalTangent
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAParabolicSplitTopology
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAParabolicStageBorel
  declarations:
  - Langlands.RealCoveringGroups.typeAParabolicChartedSpace
  - Langlands.RealCoveringGroups.typeAParabolicLeviChartedSpace
  - Langlands.RealCoveringGroups.lieGroup_typeAParabolic
  - Langlands.RealCoveringGroups.lieGroup_typeAParabolicLevi
  - Langlands.RealCoveringGroups.contMDiff_typeAParabolic_typeAParabolicLevi_subtype
  - Langlands.RealCoveringGroups.contMDiff_into_typeAParabolic_iff
  - Langlands.RealCoveringGroups.contMDiff_into_typeAParabolicLevi_iff
  - Langlands.RealCoveringGroups.contMDiff_typeAParabolicLeviRetraction
  - Langlands.RealCoveringGroups.exists_typeASmoothParabolicOrthogonalFactors
  - Langlands.RealCoveringGroups.surjective_typeAParabolicOrthogonal_tangentSum
  - Langlands.RealCoveringGroups.typeAParabolicSplitHomeomorph
  - Langlands.RealCoveringGroups.typeAParabolicStageBorelEquiv
  - Langlands.RealCoveringGroups.typeAParabolicStageBorelChartedSpace
  - Langlands.RealCoveringGroups.lieGroup_typeAParabolicStageBorel
  - Langlands.RealCoveringGroups.exists_typeASmoothStageBorelOrthogonalFactors
verification:
  alignment: pending
---

# The matrix Lie groups of the type A parabolic and Levi

**Proposition.** With the notation of the
[[node:unitary_shimura.type_a_parabolic_levi_retraction|matrix Levi projection]],
let $A_m$ be the algebra of matrices satisfying the $P_m$ vanishing
condition and let $A_m^0=A_m\cap A_{-m}$. The identifications
$A_m^\times\simeq P_m$ and $(A_m^0)^\times\simeq L_m$ endow $P_m$ and
$L_m$ with Lie group structures in their inherited topologies.
A map from a real smooth manifold into either group is smooth if and
only if its ambient matrix is smooth. In these Lie group structures,
$r_m:P_m\to L_m$ is smooth, as are the inclusions into the general
linear group. For antitone $m$, the triangular–orthogonal decomposition
gives smooth factors in $P_m$ and $\operatorname O(J)$.

**Proof.** An invertible matrix in either subgroup and its inverse
are in the indicated subalgebra. Conversely, a unit of that subalgebra
and its inverse are inverse in the ambient matrix algebra. These
identifications preserve the topology because the topology on the
units is induced by the simultaneous evaluation of a unit and its
inverse. The matrix subalgebras are finite-dimensional real normed
algebras, so their unit groups are open submanifolds. A linear left
inverse of each subalgebra inclusion identifies the smoothness
condition on the matrix coefficients with smoothness into the
subalgebra. The matrix of $r_m$ is the image of the matrix of its
argument under the linear map retaining the equal-weight entries.
This proves smoothness of the projection. For antitone $m$ the
upper triangular factor takes values in $P_m$. The smoothness
criterion applied to the original triangular factor gives its
smoothness into $P_m$. $\square$

**Corollary.** If $m$ is antitone, the sum of the inclusion
differentials
$$
T_1P_m\oplus T_1\operatorname O(J)\longrightarrow
T_1\operatorname{GL}(J,\mathbb R)
$$
is surjective.

**Proof.** The inclusion of the upper triangular subgroup into $P_m$
is smooth by the criterion in the proposition. Its composite with
the parabolic inclusion is the original upper triangular inclusion.
The sum of the triangular and orthogonal inclusion differentials
is surjective. The chain rule factors that sum through the displayed
map. $\square$

**Corollary.** Let $N_m$ be the kernel of the Levi projection
$r_m:P_m\to L_m$. Multiplication gives a homeomorphism
$N_m\times L_m\simeq P_m$ with inverse
$g\mapsto(g r_m(g)^{-1},r_m(g))$, where the first expression uses
the inclusion of $L_m$ into $P_m$.

**Proof.** The projection restricts to the identity on $L_m$.
Consequently $g r_m(g)^{-1}\in N_m$, and the two formulas are
mutually inverse. Continuity follows from continuity of the
Levi projection, the inclusion, multiplication, and inversion.
$\square$

**Corollary.** Suppose $m$ is antitone, and put
$B_L=B\cap L_m$ and $B_P=r_m^{-1}(B_L)$. The same original matrices
give an isomorphism of topological groups $B\simeq B_P$. Transporting
the upper triangular atlas along this isomorphism endows $B_P$ with a
Lie group structure. In this atlas the original triangular factor is
a smooth map into $B_P$, and with the original orthogonal factor its
pointwise product gives the identity map on the general linear group.

**Proof.** The inclusion $B\leq P_m$ and the description of the inverse
image show that the two maps given by retaining the ambient matrix
are inverse group homomorphisms. They are continuous for the inherited
topologies. The group operations are smooth in the atlas transported
along this isomorphism. Apply the isomorphism to the original smooth
upper triangular factor. The two factors still multiply to the given
matrix because the isomorphism preserves its ambient matrix. $\square$
