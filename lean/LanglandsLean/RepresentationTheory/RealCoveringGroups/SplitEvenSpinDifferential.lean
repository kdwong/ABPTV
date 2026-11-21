import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinFamilyDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalSimpleMatrixCartan
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinPathConnected

/-! # The Lie algebra and connectedness of the split even Spin realization -/

noncomputable section

open Langlands.ClassicalAndExceptionalGroups LieAlgebra
open scoped ContDiff Manifold Matrix

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance splitEvenSpinRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local notation "q[" n "]" =>
  QuadraticMap.weightedSumSquares ℝ (Sum.elim (fun _ : Fin n ↦ (1 : ℝ)) (fun _ : Fin n ↦ -1))

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
/-- In the split even Clifford realization, the real group is connected,
and its Lie algebra is the split orthogonal Lie algebra of type D with
nondegenerate Killing form. -/
theorem connectedSpace_and_nonempty_typeDLieEquiv_of_continuous_spin_iso
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [BoundarylessManifold I G] [T2Space G]
    (n : ℕ) (hn : 2 ≤ n)
    [TopologicalSpace (CliffordAlgebra q[n])] [IsModuleTopology ℝ (CliffordAlgebra q[n])]
    (e : G ≃ₜ* spinGroup q[n]) :
    ConnectedSpace G ∧
      Nonempty (GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.typeD (Fin n) ℝ) ∧
      IsKilling ℝ (GroupLieAlgebra I G) := by
  let s := Sum.elim (fun _ : Fin n ↦ (1 : ℝ)) (fun _ : Fin n ↦ (-1 : ℝ))
  let : Nontrivial (Fin n ⊕ Fin n) :=
    nontrivial_of_ne (.inl ⟨0, by omega⟩) (.inr ⟨0, by omega⟩) (by simp)
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  have hn' : 1 < n := by omega
  let : PathConnectedSpace (spinGroup q[n]) := pathConnectedSpace_split_spinGroup
    (by simpa only [Fintype.card_fin] using hn')
    (by simpa only [Fintype.card_fin] using hn')
  have hconn : ConnectedSpace G :=
    e.toHomeomorph.symm.surjective.connectedSpace e.toHomeomorph.symm.continuous
  obtain ⟨d, _⟩ := exists_orthogonalLieEquiv_of_continuous_spin_iso I s
    (fun i ↦ by cases i <;> simp [s]) e
  let d' : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so' (Fin n) (Fin n) ℝ := d
  let eD := d'.trans (LieAlgebra.Orthogonal.typeDEquivSo' (Fin n) ℝ).symm
  let : Nontrivial (Fin n) :=
    nontrivial_of_ne ⟨0, by omega⟩ ⟨1, by omega⟩ (fun h ↦ by simpa using congrArg Fin.val h)
  let : IsKilling ℝ (LieAlgebra.Orthogonal.typeD (Fin n) ℝ) := isKilling_typeDMatrix
  exact ⟨hconn, ⟨eD⟩, isKilling_of_equiv eD.symm⟩

end Langlands.RealCoveringGroups

