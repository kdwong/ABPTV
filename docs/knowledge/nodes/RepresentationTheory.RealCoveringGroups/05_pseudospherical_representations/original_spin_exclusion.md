---
id: unitary_shimura.original_spin_exclusion
title: The named split Spin comparison
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- classical_and_exceptional_groups.spin_path_connected
- classical_and_exceptional_groups.spin_clifford_closure
- classical_and_exceptional_groups.type_b_matrix_killing
- unitary_shimura.spin_family_differential
- unitary_shimura.original_cartan_center_bound
- unitary_shimura.algebraic_adjoint_graph
- unitary_shimura.algebraic_isogeny_center
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSpinExclusion
  declarations:
  - Langlands.RealCoveringGroups.nonempty_spinMulHomeomorph_of_hasCartanType_of_card_complexCenter_le
  - Langlands.RealCoveringGroups.nonempty_original_spinMulHomeomorph_of_antiFixed_cartan_type
verification:
  alignment: pending
---

# The named split Spin comparison

**Proposition.** Retain the hypotheses on the group, Borel, involution
and cover in [[result:5.1]]. Suppose that the splitting Cartans negated
by the involution have type $`B_r`$ for $`r\geq2`$. Then the original real
point group is isomorphic as a topological group to
$`\mathrm{Spin}(r+1,r)`$.

**Proof.** Use the real quadratic form of signature $`(r+1,r)`$ and take
the algebraic closure of the Clifford left multiplication
representation. The real Spin group is path connected, so the closure
is smooth and geometrically connected. Its real points are
topologically isomorphic to the original Clifford Spin group.

The orthogonal Lie algebra comparison identifies the tangent Lie
algebra of the closure with the split odd orthogonal Lie algebra.
The same Lie algebra describes the original group by the type $`B_r`$
Cartan comparison. It has zero center. The algebraic adjoint graph
therefore gives an étale central isogeny from the original
algebraically simply connected group to the Clifford closure.

The Cartan determinant of type $`B_r`$ is two. The complex center of
the original group is consequently finite of order at most two.
The induced map of complex centers is surjective, so the complex
center of the closure is finite. It contains the two scalar points
given by $`I`$ and $`-I`$. The complex center criterion proves that the
isogeny is an isomorphism. Its real point map followed by the Clifford
comparison gives the asserted topological group isomorphism.
$`\square`$
