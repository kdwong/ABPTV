---
id: unitary_shimura.type_a_parabolic_levi_retraction
title: The Levi projection of the type A matrix parabolic
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cocharacter_conjugation
- unitary_shimura.type_a_positive_determinant
- unitary_shimura.type_a_triangular_orthogonal_factors
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAParabolicLeviRetraction
  declarations:
  - Langlands.RealCoveringGroups.typeAParabolicLeviSubgroup
  - Langlands.RealCoveringGroups.typeAParabolicLeviRetraction
  - Langlands.RealCoveringGroups.typeAParabolicLeviRetraction_comp_inclusion
  - Langlands.RealCoveringGroups.typeAParabolic_inf_orthogonal_eq_levi_inf
  - Langlands.RealCoveringGroups.typeAUpperTriangular_le_parabolic
  - Langlands.RealCoveringGroups.range_typeAParabolicLeviRetraction_comp_borel
  - Langlands.RealCoveringGroups.comap_typeAParabolicLeviRetraction_borel_eq
  - Langlands.RealCoveringGroups.exists_typeAParabolicOrthogonalFactors
  - Langlands.RealCoveringGroups.exists_typeALeviTriangularOrthogonalFactors
verification:
  alignment: pending
---

# The Levi projection of the type A matrix parabolic

**Definition.** Let $J$ be a finite linearly ordered coordinate set, let
$m:J\to\mathbb Z$, and let $P_m$ be the subgroup of
$\operatorname{GL}(J,\mathbb R)$ preserving the filtration of the
diagonal cocharacter with weights $m_i$. Thus $g\in P_m$ if and only if
$g_{ij}=0$ whenever $m_i<m_j$. Put $L_m=P_m\cap P_{-m}$ and
$K=\operatorname O(J)$.

**Proposition.** The map $r_m:P_m\to L_m$ retaining exactly the
entries $g_{ij}$ with $m_i=m_j$ is a homomorphism and restricts to
the identity on $L_m$. One has $P_m\cap K=L_m\cap K$.
If $m$ is antitone, then the upper triangular subgroup $B$ lies in
$P_m$, the image $r_m(B)$ is $B\cap L_m$, and the inverse image of
$B\cap L_m$ under $r_m$ is $B$. In this case $P_mK$ is the full
general linear group, and $(B\cap L_m)(K\cap L_m)=L_m$.

**Proof.** Membership in both stabilizers is equivalent to vanishing
between coordinates of unequal weight. Specialization at zero of the
polynomial conjugation family is a group homomorphism whose matrix
entries are the prescribed entries of $r_m$. Its image therefore
lies in $L_m$, where the entry formula gives the identity.

If $g\in P_m\cap K$, then $g^t=g^{-1}\in P_m$. Applying the defining
vanishing condition to $g$ and $g^t$ gives zero in both directions
between unequal weights. Thus $g\in L_m\cap K$. The reverse inclusion
follows from $L_m\subseteq P_m$. For antitone weights, $m_i<m_j$
implies $j<i$. Consequently $B\subseteq P_m$. The projection
preserves upper triangularity and fixes $B\cap L_m$, so its image
on $B$ equals that intersection. Conversely, suppose $r_m(g)$ is
upper triangular and $j<i$. If $m_i=m_j$, the lower entry of
$g$ at $(i,j)$ is the corresponding entry of $r_m(g)$.
If $m_i\ne m_j$, antitonicity gives $m_i<m_j$ and the parabolic
condition makes the entry vanish. This proves the inverse image
assertion. The triangular–orthogonal factorization
$BK=\operatorname{GL}(J,\mathbb R)$ gives $P_mK$.
If $g\in L_m$ and $g=bk$ is such a factorization, then
$k=b^{-1}g\in P_m\cap K=L_m\cap K$. It follows that
$b=gk^{-1}\in B\cap L_m$. $\square$
