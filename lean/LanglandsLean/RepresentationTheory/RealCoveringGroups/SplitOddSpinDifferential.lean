import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinFamilyDifferential
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinPathConnected
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeBMatrixKilling

/-! # Connectedness and the split Lie algebra of the odd spin group -/

noncomputable section

open Langlands.ClassicalAndExceptionalGroups LieAlgebra
open scoped ContDiff Manifold Matrix

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance splitOddSpinLieGroupRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local notation "q[" n "]" => QuadraticMap.weightedSumSquares ℝ
  (Sum.elim (fun _ : Fin (n+1) ↦ (1 : ℝ)) (fun _ : Fin n ↦ -1))

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
/-- The split odd Clifford spin group is connected, and the differential
of its orthogonal action identifies its Lie algebra with the split type B
matrix Lie algebra. Rank one uses the two sheets of the negative quadric. -/
theorem connectedSpace_and_nonempty_typeBLieEquiv_of_continuous_spin_iso
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [BoundarylessManifold I G] [T2Space G] (n : ℕ) (hn : 0 < n)
    [TopologicalSpace (CliffordAlgebra q[n])] [IsModuleTopology ℝ (CliffordAlgebra q[n])]
    (e : G ≃ₜ* spinGroup q[n]) :
    ConnectedSpace G ∧
      Nonempty (GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.typeB (Fin n) ℝ) ∧
      IsKilling ℝ (GroupLieAlgebra I G) := by
  let : PathConnectedSpace (spinGroup q[n]) := by
    by_cases hn₁ : n = 1
    · subst n
      exact pathConnectedSpace_spinGroup_of_one_negative_coordinate (by simp)
    · exact pathConnectedSpace_split_spinGroup (by simp; omega) (by simp; omega)
  have hconn : ConnectedSpace G :=
    e.toHomeomorph.symm.surjective.connectedSpace e.toHomeomorph.symm.continuous
  obtain ⟨d⟩ := nonempty_typeBLieEquiv_of_continuous_spin_iso I n hn e
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let : IsKilling ℝ (LieAlgebra.Orthogonal.typeB (Fin n) ℝ) := isKilling_typeB
  exact ⟨hconn, ⟨d⟩, isKilling_of_equiv d.symm⟩

end Langlands.RealCoveringGroups
