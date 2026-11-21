---
id: unitary_shimura.type_c_spherical_phase_weights
title: Phase weights on the compact Cartan fixed space in type C
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.periodic_simultaneous_weights
- unitary_shimura.type_c_compact_normalizer
- unitary_shimura.symplectic_coordinate_rotations
- unitary_shimura.type_c_double_edge_rotations
- unitary_shimura.type_c_prescribed_root_rotations
- unitary_shimura.symplectic_matrix_root_system
- unitary_shimura.symplectic_orthogonal_complex_action
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Remark 12.3 and Lemma 12.4, p. 732
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCSphericalPhaseWeights
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPrescribedPhaseWeights
  declarations:
  - Langlands.RealCoveringGroups.typeCCompactPhases
  - Langlands.RealCoveringGroups.typeCCompactCoordinatePhase
  - Langlands.RealCoveringGroups.typeCCompactCoordinatePhase_zero
  - Langlands.RealCoveringGroups.typeC_spherical_fixed_eq_iSup_boundedEvenPhaseWeights
  - Langlands.RealCoveringGroups.typeC_abs_phaseWeight_sub_le_two
  - Langlands.RealCoveringGroups.typeC_integralPhaseWeight_level_bounds
  - Langlands.RealCoveringGroups.typeC_spherical_fixed_eq_iSup_phaseWeights_of_level_two
  - Langlands.RealCoveringGroups.exists_typeC_phaseCurves_of_prescribed_level_two
  - Langlands.RealCoveringGroups.typeC_prescribed_spherical_fixed_eq_iSup_phaseWeights_of_level_two
  - Langlands.RealCoveringGroups.exists_typeC_phaseCurves_of_prescribed_level_two_of_matrix_exponential
  - Langlands.RealCoveringGroups.typeC_sum_phaseWeights_eq_of_irreducible
  - Langlands.RealCoveringGroups.typeC_boundedEvenPhaseWeight_eq_zero_of_sum_eq_zero
  - Langlands.RealCoveringGroups.typeC_spherical_fixed_eq_zeroPhaseWeight_of_nonzero_zeroPhaseWeight
  - Langlands.RealCoveringGroups.typeC_coordinateQuarter_apply_of_boundedEvenWeight
verification:
  alignment: pending
---

# Phase weights on the compact Cartan fixed space in type C

Let $K=\operatorname{Sp}(2n,\mathbb R)\cap\operatorname O(2n)$ and let $M$ be its intersection with the diagonal symplectic subgroup. Write $\beta_j(t)$ for the coordinate rotation with angle $t$ in the plane spanned by the $j$th and $(n+j)$th coordinate vectors. For distinct indices $j,k$, let $\alpha_{jk}(t)$ act by the same real rotation of angle $t$ on the $j,k$ coordinate plane and on the $(n+j),(n+k)$ coordinate plane, fixing the remaining coordinates.

**Theorem.** Let $\rho$ be a smooth representation of $K$ on a finite-dimensional complex vector space $V$. Assume the coordinate curves $\beta_j$ and $\alpha_{jk}$ are smooth. Suppose all eigenvalues of $i\,d\rho(\beta_j'(0))$ and $i\,d\rho(\alpha_{jk}'(0))$ have absolute value at most two. Set $D_j=d\rho(\beta_j'(0))$. Then
$$
V^M=\bigoplus_{m}\bigcap_{j=1}^{n}\ker(D_j+i m_j\operatorname{id}_V),
$$
where $m$ ranges over the tuples in $\{-2,0,2\}^{n}$ satisfying $|m_j-m_k|\leq 2$ for all $j,k$. In particular, every tuple indexing a nonzero summand has all its nonzero coordinates of the same sign.

For every simultaneous integral phase weight $w$ of $V$, the same spectral bounds give $|w_j|\leq 2$ and $|w_j-w_k|\leq 2$. The long rotation gives the first inequality. For the second, its proof below uses the short rotation and the phase eigenvalues of a nonzero vector of weight $w$.

**Proof.** The diagonal orthogonal symplectic matrices are precisely the products of the coordinate half turns $\beta_j(\pi)$. The coordinate phases commute and have period $2\pi$. The simultaneous-weight theorem therefore gives the direct sum over all tuples in $\{-2,0,2\}^{n}$. For distinct $j,k$, the curve $t\mapsto\beta_j(t)\beta_k(-t)$ is conjugate to $\alpha_{jk}(t)$ by a fixed element of $K$. On a nonzero vector in the summand indexed by $m$, the imaginary differential of the product curve acts by $m_j-m_k$. Conjugating gives this eigenvalue for the imaginary differential of $\alpha_{jk}$. Its absolute value is at most two. Thus only the asserted tuples can have nonzero summands. $\square$

**Corollary.** Assume that the split Cartan and its Lie algebra are given in the diagonal symplectic coordinates of the prescribed root comparison. Assume that the group and Lie algebra identifications intertwine the exponentials and that the projected prescribed rotations are smooth. If $\rho$ has level at most two for the projected prescribed rotations, the same decomposition holds.

**Proof.** In the dual basis of the first diagonal block, $2e_j$ and $e_j-e_k$ for $j\ne k$ are roots. The exponential comparison identifies their prescribed rotations with $\beta_j$ and $\alpha_{jk}$ up to reversal of the parameter. Reversal preserves smoothness and negates the imaginary differential, so the spectral bounds in the theorem follow from the bounds for the prescribed family. $\square$

**Proposition.** Suppose $\rho$ is irreducible. All nonzero joint phase weight spaces have the same total weight $\sum_j m_j$. Under the hypotheses of the theorem, if the zero phase weight space is nonzero, it equals $V^M$.

**Proof.** In the faithful complex matrix representation of $K$, the curve $c(t)=\prod_j\beta_j(t)$ has scalar matrix $e^{it}\operatorname{id}$. Hence $c(t)$ is central in $K$, and $\rho(c(t))$ is scalar by Schur's lemma. On the space of weight $m$, it acts by $\exp(-it\sum_j m_j)$. Equality of the scalars on two nonzero weight spaces for all $t$, followed by differentiation at zero, gives equality of their total weights. The decomposition theorem implies that each weight indexing a nonzero summand of $V^M$ has entries in $\{-2,0,2\}$ and that all its nonzero entries have the same sign. Such a weight has total zero only when all its coordinates vanish. $\square$

**Proposition.** On a joint weight space of weight $m\in\{-2,0,2\}^n$, the coordinate quarter turn $\beta_j(\pi/2)$ acts by $1$ if $m_j=0$ and by $-1$ if $m_j=\pm 2$.

**Proof.** The phase on this space at parameter $t$ is $e^{-i m_jt}$. Substitution of $t=\pi/2$ gives the two scalar values. $\square$
