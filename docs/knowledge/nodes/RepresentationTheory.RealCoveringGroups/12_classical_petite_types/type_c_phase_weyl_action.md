---
id: unitary_shimura.type_c_phase_weyl_action
title: The compact Weyl action on type C phase weights
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_c_spherical_phase_weights
- unitary_shimura.type_c_compact_normalizer
- unitary_shimura.spherical_multiplicity_dual_invariants
- unitary_shimura.irreducible_permuted_lines
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPhaseWeylAction
  declarations:
  - Langlands.RealCoveringGroups.typeC_normalizer_intertwines_phase
  - Langlands.RealCoveringGroups.typeC_phaseQuarter_lifts_coordinateSign
  - Langlands.RealCoveringGroups.typeC_normalizer_invariants_eq_cartan_invariants
  - Langlands.RealCoveringGroups.typeC_normalizer_maps_jointPhaseWeight
  - Langlands.RealCoveringGroups.typeC_exists_perm_of_boundedEvenPhaseWeight_sum_eq
  - Langlands.RealCoveringGroups.typeC_fixedWeyl_irreducible_of_phaseLines
  - Langlands.RealCoveringGroups.typeC_sphericalMultiplicity_irreducible_of_phaseLines
verification:
  alignment: pending
---

# The compact Weyl action on type C phase weights

**Theorem.** Let $K$ be the standard compact subgroup of the split symplectic group, and let $M$ be its diagonal Cartan intersection. Let $V$ be a smooth irreducible finite-dimensional complex representation of $K$ with $V^M\ne 0$. Suppose the coordinate phase curves are smooth and that $V^M$ is spanned by the joint phase spaces of weights $m\in\{-2,0,2\}^n$ with $|m_i-m_j|\le 2$ for all $i,j$. If each such joint phase space has dimension at most one, then the Weyl representation on $V^M$ and the spherical multiplicity representation are irreducible.

**Proof.** A compact normalizer element acts in complex coordinates by a monomial matrix. If its underlying permutation is $p$, then it intertwines the phase rotation of coordinate $i$ with that of coordinate $p(i)$. Differentiation gives the action $m\mapsto m\circ p^{-1}$ on joint phase weights. The compact normalizer realizes every permutation. The scalar phase circle is central, so all nonzero joint weight spaces have the same total weight. Every bounded even tuple has all its nonzero entries of the same sign. Its total weight determines the sign and the number of nonzero entries whenever it has a nonzero entry. Thus the nonzero summands are permuted transitively.

The coordinate quarter turn represents the sign change of that coordinate in the Weyl quotient. It acts by $-1$ when the coordinate is in the support and by $1$ otherwise. The common total weight and the support determine the tuple, so these operators distinguish the lines. The criterion for transitively permuted lines proves irreducibility of the fixed space. The multiplicity representation is its contragredient and is therefore irreducible. $\square$
