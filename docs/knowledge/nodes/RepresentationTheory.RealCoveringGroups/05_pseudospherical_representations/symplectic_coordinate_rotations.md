---
id: unitary_shimura.symplectic_coordinate_rotations
title: Symplectic coordinate rotations and the covering Cartan center
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.symplectic_compact_cartan
- unitary_shimura.connected_abelian_cover
- unitary_shimura.rank_one_rotation_lift
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticCoordinateRotations
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticSignConjugacy
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticLiftedSignLattice
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticShortRootRotations
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticRootRotationRescaling
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticStandardRootExponentials
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixRootEndpoints
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticRootFamilyEndpoints
  declarations:
    - Langlands.RealCoveringGroups.symplecticCoordinateRotations
    - Langlands.RealCoveringGroups.continuous_symplecticCoordinateRotations
    - Langlands.RealCoveringGroups.connectedSpace_range_symplecticCoordinateRotations
    - Langlands.RealCoveringGroups.commute_range_symplecticCoordinateRotations
    - Langlands.RealCoveringGroups.range_symplecticCorootSigns_le_range_coordinateRotations
    - Langlands.RealCoveringGroups.commute_preimage_symplecticCorootSigns
    - Langlands.RealCoveringGroups.commute_preimage_symplectic_of_sq_eq_one
    - Langlands.RealCoveringGroups.map_center_preimage_eq_of_symplectic_sq_eq_one
    - Langlands.RealCoveringGroups.existsUnique_symplecticCoordinateRotationsLift
    - Langlands.RealCoveringGroups.symplecticHalfTurnAngles
    - Langlands.RealCoveringGroups.symplecticCoordinateRotations_comp_halfTurnAngles
    - Langlands.RealCoveringGroups.symplecticLiftedSign_eq_one_of_sum_eq_zero
    - Langlands.RealCoveringGroups.kernel_not_mem_closure_symplecticLiftedSign_differences
    - Langlands.RealCoveringGroups.symplecticLiftedHalfTurn_sq_eq
    - Langlands.RealCoveringGroups.map_closure_symplecticLiftedSign_differences
    - Langlands.RealCoveringGroups.exists_symplecticCoordinateRotationsLift_with_shortCoroot_subgroup
    - Langlands.RealCoveringGroups.symplecticBlockInclusion
    - Langlands.RealCoveringGroups.symplecticBlockInclusion_apply_index
    - Langlands.RealCoveringGroups.symplecticBlockInclusion_coordinateRotations
    - Langlands.RealCoveringGroups.symplecticPairEquiv
    - Langlands.RealCoveringGroups.symplecticPlaneRotation
    - Langlands.RealCoveringGroups.symplecticPlaneRotationPlus
    - Langlands.RealCoveringGroups.symplecticPlaneRotationPlus_matrix
    - Langlands.RealCoveringGroups.commute_of_projected_lift_curve
    - Langlands.RealCoveringGroups.symplecticPlaneRotation_lift_pi_eq_coordinate_difference
    - Langlands.RealCoveringGroups.symplecticPlaneRotationPlus_lift_pi_eq_coordinate_difference
    - Langlands.RealCoveringGroups.exists_symplectic_rescale_root_exponentials
    - Langlands.RealCoveringGroups.symplectic_lift_pi_eq_of_rescaled_root_exponentials
    - Langlands.RealCoveringGroups.symplecticCoordinateRotation_single_eq_exp
    - Langlands.RealCoveringGroups.symplecticPlaneRotation_eq_exp
    - Langlands.RealCoveringGroups.symplecticPlaneRotationPlus_eq_exp
    - Langlands.RealCoveringGroups.symplectic_root_lift_endpoint_of_rescaled_generators
    - Langlands.RealCoveringGroups.symplecticCoverOfEquiv
    - Langlands.RealCoveringGroups.symplectic_prescribed_root_endpoint_at_positions
    - Langlands.RealCoveringGroups.symplectic_prescribed_involutive_endpoint_subgroup
    - Langlands.RealCoveringGroups.symplectic_prescribed_endpoint_shapes
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Symplectic coordinate rotations and the covering Cartan center

Let \(I\) be a finite set. Work in the actual real symplectic matrix group
\(G=\operatorname{Sp}(2|I|,\mathbb R)\), with its standard matrix
topology. For \(t\in\mathbb R^I\), set
\[
R(t)=\begin{pmatrix}
\operatorname{diag}(\cos t_i)&-\operatorname{diag}(\sin t_i)\\
\operatorname{diag}(\sin t_i)&\operatorname{diag}(\cos t_i)
\end{pmatrix}.
\]
This is a named coordinate-rotation construction, not a replacement
definition of a torus. Let \(M=q(\mathbb Z^I)\) be the standard compact
diagonal Cartan identified in the
[[node:unitary_shimura.symplectic_compact_cartan|matrix comparison]].

**Proposition.** The map \(R:\mathbb R^I\to G\) is a continuous group
homomorphism. Its image is connected and abelian and contains \(M\).
For every central double cover \(p:E\to G\) whose total group is a
Hausdorff topological group and whose projection is a covering map,
\[
p^{-1}(M)\text{ is abelian},\qquad
p\bigl(Z(p^{-1}(M))\bigr)=M.
\]
No connectedness assumption is imposed on \(E\) or on \(p^{-1}(M)\).

**Proof.** The diagonal blocks commute. The identities
\(\sin^2 u+\cos^2 u=1\) and the addition formulas show, by block
multiplication, that \(R(t)\) preserves \(J\) and
\(R(t+s)=R(t)R(s)\). Its entries are continuous functions of \(t\).
Its image is connected, as the continuous image of \(\mathbb R^I\),
and is abelian, as the image of an abelian group. For every integral tuple
\(x\), the identities \(\sin(\pi x_i)=0\) and
\(\cos(\pi x_i)=(-1)^{x_i}\) give \(R(\pi x)=q(x)\), proving
\(M\subseteq R(\mathbb R^I)\).

The [[node:unitary_shimura.connected_abelian_cover|connected-abelian-cover theorem]]
therefore makes \(p^{-1}(R(\mathbb R^I))\) abelian, without a
connectedness hypothesis on that inverse image. Its subgroup
\(p^{-1}(M)\) is abelian. Its center is consequently the whole
subgroup, and the surjectivity of the original cover over \(M\) proves
the stated image equality. \(\square\)

**Corollary.** Let \(H\leq G\) have exponent dividing two. Then \(p^{-1}(H)\)
is abelian and \(p(Z(p^{-1}(H)))=H\). The conclusion also holds after
transport of the base group and subgroup by a topological group isomorphism.

**Proof.** By the [[node:unitary_shimura.symplectic_compact_cartan|symplectic conjugacy theorem]],
there is \(g\in G\) such that \(g^{-1}Hg\subseteq M\). Choose \(k\in E\)
with \(p(k)=g\). Conjugation by \(k^{-1}\) carries \(p^{-1}(H)\) into the
abelian subgroup \(p^{-1}(M)\). The center of \(p^{-1}(H)\) is consequently
the whole subgroup and its image is \(H\). A topological group isomorphism
of the base preserves the covering-map property, surjectivity, and the
square-one condition. \(\square\)

**Proposition.** Suppose \(I\ne\varnothing\), and let \(\epsilon\) be the
nonidentity element of the kernel of \(p\). The homomorphism \(R\) has
a unique continuous homomorphism lift \(\widetilde R:\mathbb R^I\to E\).
Let \(e_i\) denote the \(i\)-th coordinate vector, and let \(H\) be the
subgroup generated by all \(\widetilde R(\pi(e_i-e_j))\).
Then \(\epsilon\notin H\), and \(p(H)\) is the subgroup of \(M\)
generated by the evaluations at minus one of the short type-\(C\)
coroots \(e_i\pm e_j\), \(i\ne j\).

**Proof.** The covering-space lifting theorem gives the unique continuous
lift taking \(0\) to the identity. For each fixed \(s\in\mathbb R^I\),
the maps \(t\mapsto\widetilde R(s+t)\) and
\(t\mapsto\widetilde R(s)\widetilde R(t)\) project to the same map and
agree at \(0\), so the lift is a homomorphism. Write
\(u_i=\widetilde R(\pi e_i)\). Each \(u_i^2\) belongs to the kernel,
since \(R(\pi e_i)\) is a sign matrix. A simultaneous permutation of
the two sets of symplectic coordinates interchanges the corresponding
rotation curves. Conjugating by a lift of the permutation matrix and
using uniqueness gives conjugate half-turns. The squares are central,
so \(u_i^2=c\) for a single \(c\in E\).

Every element of \(H\) is \(\widetilde R(\pi x)\) for an integral
tuple \(x\) with \(\sum_i x_i=0\). If \(R(\pi x)=1\), then \(x=2y\)
for an integral tuple \(y\). The homomorphism identity gives
\(\widetilde R(\pi x)=\prod_i u_i^{2y_i}=c^{\sum_i y_i}=1\).
This proves the exclusion of \(\epsilon\). The evaluations of
\(e_i-e_j\) and \(e_i+e_j\) at minus one coincide because the tuples
differ by \(2e_j\). These evaluations give the asserted image.
\(\square\)

**Proposition.** Let \(i,j\in I\) be distinct. Write \(P(t)\) for the
rotation whose matrix on the \(i,j\) coordinates in each real symplectic
block is
\[
\begin{pmatrix}\cos t&\sin t\\-\sin t&\cos t\end{pmatrix},
\]
extended by the identity on the remaining coordinate pairs. Put
\(D(t)=R(te_i)\) and \(P^+(t)=D(\pi/2)P(t)D(\pi/2)^{-1}\).
The identity-based lifts of \(P\) and \(P^+\) both have value
\(u_i u_j^{-1}\) at \(\pi\).

**Proof.** Set \(g=D(\pi/2)P(\pi/4)\). On the two selected
symplectic pairs, matrix multiplication gives
\(gR(t(e_i-e_j))=P(t)g\). Each factor of \(g\) is the endpoint
of a path based at the identity that acts only on the selected
pairs. The projection \(R(\pi(e_i-e_j))\) is minus the identity
on those pairs. Each path therefore commutes with this projection.
If \(f\) is a lifted path and \(y\) lifts this sign matrix, the maps
\(s\mapsto f(s)y\) and \(s\mapsto yf(s)\) have the same projection and
agree at the initial point. Uniqueness of lifts shows that the
lifted factors of \(g\) commute with \(y\).

The matrix identity intertwines the lifted rotations by uniqueness
of lifts. Evaluating at \(\pi\) and using the commutation just proved
identifies the endpoint of the lift of \(P\) with
\(\widetilde R(\pi(e_i-e_j))=u_i u_j^{-1}\).
The path \(D\) also commutes with the projection of this endpoint.
Conjugation by its lift at \(\pi/2\) therefore fixes the endpoint
and gives the same value for the lift of \(P^+\). \(\square\)

**Proposition.** Write \(E_{pq}^{\mathrm{sp}}\) for the standard
symplectic root matrix with entry one at \((p,q)\), and label the two
positions of the \(i\)-th symplectic pair by \(i^+,i^-\). The standard
curves have matrix exponential formulas
\[
\begin{aligned}
R(-te_i)&=\exp\bigl(t(E_{i^+i^-}^{\mathrm{sp}}-E_{i^-i^+}^{\mathrm{sp}})\bigr),\\
 P(t)&=\exp\bigl(t(E_{i^+j^+}^{\mathrm{sp}}-E_{j^+i^+}^{\mathrm{sp}})\bigr),\\
 P^+(t)&=\exp\bigl(t(E_{i^-j^+}^{\mathrm{sp}}-E_{j^+i^-}^{\mathrm{sp}})\bigr).
\end{aligned}
\]

**Proof.** All three curves are one-parameter subgroups. For \(P^+\),
the quarter-turn conjugation gives diagonal blocks \((\cos t)I_2\) and
off-diagonal blocks \(-(\sin t)S\), \((\sin t)S\) on the two chosen
pairs, where \(S=\begin{pmatrix}0&1\\1&0\end{pmatrix}\). Each curve
is constant on its complementary pairs. Differentiating the entries at
zero gives the three displayed differences of root matrices. The
exponential formula for a differentiable matrix one-parameter subgroup
gives the identities. \(\square\)

**Proposition.** Let \(H,X,Y\in\mathfrak{sp}(2|I|,\mathbb R)\), with
\(H\) diagonal, \([H,X]=2X\), and \([H,Y]=-2Y\). For
\(c\in\mathbb R^\times\), let \(\gamma\) and \(\rho\) be the
identity-based lifts through \(p\) of
\[
t\longmapsto\exp\bigl(t(cX-c^{-1}Y)\bigr),\qquad
t\longmapsto\exp\bigl(t(X-Y)\bigr).
\]
If \(p(\gamma(\pi))\) is diagonal, then
\(\gamma(\pi)=\rho(\operatorname{sgn}(c)\pi)\).

**Proof.** Put \(a=-\tfrac12\log|c|\). Conjugation by \(\exp(aH)\)
multiplies \(X\) by \(e^{2a}\) and \(Y\) by \(e^{-2a}\).
The resulting coefficients on \(X\) and \(-Y\) both equal
\(\operatorname{sgn}(c)\). Naturality of the matrix exponential therefore
intertwines the first rotation with the second at angle
\(\operatorname{sgn}(c)t\). The path \(s\mapsto\exp(saH)\) is
diagonal, so its lift starting at the identity commutes with
\(\gamma(\pi)\) by uniqueness of lifts. Lift the intertwining identity
and evaluate at \(\pi\). The lifted conjugation fixes \(\gamma(\pi)\),
which gives the assertion. \(\square\)

**Corollary.** Let \(p,q\) be distinct matrix positions on the
\(i\)-th and \(j\)-th symplectic pairs, and let \(\gamma\) be the
identity-based lift of the rotation with generator
\(cE_{pq}^{\mathrm{sp}}-c^{-1}E_{qp}^{\mathrm{sp}}\),
where \(c\ne0\). Assume that the opposite root vectors are normalized
by a diagonal coroot and that the projected half-turn is diagonal. If
\(i=j\), then \(\gamma(\pi)\) is \(u_i\) or \(u_i^{-1}\). If
\(i\ne j\), then \(\gamma(\pi)=u_i u_j^{-1}\).

**Proof.** The diagonal conjugation reduces the computation to a
standard generator, with angle \(\pi\) or \(-\pi\). A single pair
gives the coordinate rotation. For distinct pairs, two positions in the
same block give \(P\), and two positions in opposite blocks give
\(P^+\) with the order of the positions determining the angle sign.
Uniqueness of lifts identifies reversal of a one-parameter subgroup
with inversion. The lifts \(u_i,u_j\) commute and have the same square,
so \((u_i u_j^{-1})^2=1\). The two signs of the angle thus give the
same value on distinct pairs. \(\square\)

**Proposition.** Suppose a prescribed normalized root family is given on
the split Cartan of a symplectic group, with the differential and group
Cartans identified with their full diagonal subgroups. Let
\(m_\alpha\) be its lifted half-turns. If one \(m_\alpha\) has nontrivial
square, then
\[
 \langle m_\alpha\mid m_\alpha^2=1\rangle
 =\langle u_i u_j^{-1}\mid i,j\in I\rangle.
\]

**Proof.** The Cartan involution sends the upper root vector to the
opposite weight space up to sign. The rank-one bracket relations give
reciprocal coefficients on the two standard matrix generators. The
projected rotation is the exponential of their normalized difference,
so the preceding corollary applies to each \(m_\alpha\). Every two-pair
endpoint has square one. A nontrivial square therefore occurs on a
single pair, and the coordinate half-turn squares all agree. This
excludes all one-pair endpoints from the generators on the left.

Conversely, for \(i\ne j\) the difference of the \(i\)-th and \(j\)-th
coordinates in the first diagonal block is a root of the full diagonal
Cartan. Applying the corollary at these specified positions gives the
prescribed endpoint \(u_i u_j^{-1}\), which has square one.
The case \(i=j\) gives the identity. \(\square\)

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/05_pseudospherical_representations/symplectic_coordinate_rotations.md) includes supplementary proofs for this entry.
