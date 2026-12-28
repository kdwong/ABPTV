import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.ComplexifiedDerivedAdjoint
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteSubrepresentationDifferential

/-! # Smoothness of the actual complexified derived adjoint action -/

noncomputable section

open LieAlgebra
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {EG HG EK HK G K : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K]

local instance smoothDerivedAdjointTangentFinite : FiniteDimensional ℝ (GroupLieAlgebra IG G) :=
  inferInstanceAs (FiniteDimensional ℝ EG)

local notation "D" => derivedSeries ℝ (GroupLieAlgebra IG G) 1

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The same actual derived adjoint action used by the Cartan argument
is smooth and finite dimensional whenever the compact inclusion is smooth. -/
theorem isSmoothFiniteRepresentation_complexifiedDerivedAdjoint
    (i : K →* G) (hi : ContMDiff IK IG ∞ i) :
    ∃ h : Module.Finite ℂ (ℂ ⊗[ℝ] D),
      IsSmoothFiniteRepresentation (I := IK) h (complexifiedDerivedAdjoint (I := IG) i) := by
  let J : (ℂ ⊗[ℝ] D) →ₗ[ℂ] (ℂ ⊗[ℝ] GroupLieAlgebra IG G) :=
    (D).incl.toLinearMap.baseChange ℂ
  have hker : LinearMap.ker (D).incl.toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr (fun x y h ↦ Subtype.ext h)
  let p := (D).incl.toLinearMap.leftInverse
  have hleft : Function.LeftInverse (p.baseChange ℂ) J := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c X =>
      simp only [J, LinearMap.baseChange_tmul]
      exact congrArg (fun Y : D ↦ c ⊗ₜ[ℝ] Y)
        (LinearMap.leftInverse_apply_of_inj hker X)
  have hinter (k : K) (z : ℂ ⊗[ℝ] D) :
      J (complexifiedDerivedAdjoint (I := IG) i k z) =
        complexifiedGroupAdjoint (I := IG) i k (J z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c X =>
      simp only [J, complexifiedDerivedAdjoint_tmul, LinearMap.baseChange_tmul,
        complexifiedGroupAdjoint_tmul]
      rfl
  obtain ⟨hV, hsm⟩ := isSmoothFiniteRepresentation_complexifiedGroupAdjoint (I := IG) i hi
  let hD : Module.Finite ℂ (ℂ ⊗[ℝ] D) := inferInstance
  exact ⟨hD, isSmoothFiniteRepresentation_of_injective_intertwining hV hD
    (complexifiedGroupAdjoint (I := IG) i) (complexifiedDerivedAdjoint (I := IG) i)
    hsm J hleft.injective hinter⟩

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.isSmoothFiniteRepresentation_complexifiedDerivedAdjoint
