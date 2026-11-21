import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoinductionExactness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactInductionHaarPairing
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Group.PUnit

/-! # Invariant positive forms on finite-dimensional smooth compact representations -/

noncomputable section

open Representation MeasureTheory
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance (priority := 25) compactFiniteModuleReal
    (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V

local instance (priority := 25) compactFiniteScalarTower
    (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

set_option backward.isDefEq.respectTransparency false in
/-- A finite-dimensional smooth representation of a compact group
admits an invariant positive definite form. Pull back the Haar form
along the orbit map into coinduction from the trivial group.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem exists_invariantInnerProduct_of_smoothFinite_compact
    {K E H V : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [MeasurableMul K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H K]
    [AddCommGroup V] [Module ℂ V]
    (μ : Measure K) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    [Measure.IsMulRightInvariant μ]
    (ρ : Representation ℂ K V) (hV : Module.Finite ℂ V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ) :
    ∃ H : InnerProductSpace.Core ℂ V,
      ∀ k v w, H.inner (ρ k v) (ρ k w) = H.inner v w := by
  let : Module.Finite ℂ V := hV
  let F := EuclideanSpace ℂ (Fin (Module.finrank ℂ V))
  let e : V ≃ₗ[ℂ] F :=
    (Module.finBasis ℂ V).equivFun.trans
      (EuclideanSpace.equiv (Fin (Module.finrank ℂ V)) ℂ).symm.toLinearEquiv
  let i : PUnit.{1} →* K := 1
  let τ := Representation.trivial ℂ PUnit.{1} F
  let l : IntertwiningMap (ρ.comp i) τ := ⟨e.toLinearMap, fun c ↦ by
    have hc : i c = 1 := rfl
    apply LinearMap.ext
    intro v
    change e (ρ (i c) v) = e v
    rw [hc, map_one, Module.End.one_apply]⟩
  let T := smoothLocallyFinitePart I (coind i τ)
  let j : ρ.IntertwiningMap T.toRepresentation :=
    (smoothCompactCoinducedIntertwiningEquiv i ρ τ hV hρ).symm l
  have hj (v : V) : (j v).val.val 1 = e v := by
    change e (ρ 1 v) = e v
    rw [map_one, Module.End.one_apply]
  have hinj : Function.Injective j := fun v w h ↦ e.injective (by
    rw [← hj v, ← hj w, h])
  obtain ⟨B, _, hB⟩ := exists_compactInductionHaarPairing (IK := I) i τ μ
  let H : InnerProductSpace.Core ℂ V :=
    { inner := fun v w ↦ B.inner (j v) (j w)
      conj_inner_symm := fun v w ↦ B.conj_inner_symm (j v) (j w)
      re_inner_nonneg := fun v ↦ B.re_inner_nonneg (j v)
      add_left := fun v w u ↦ by rw [map_add, B.add_left]
      smul_left := fun v w z ↦ by rw [map_smul, B.smul_left]
      definite := fun v hv ↦ hinj ((B.definite (j v) hv).trans (map_zero j).symm) }
  refine ⟨H, fun k v w ↦ ?_⟩
  change B.inner (j (ρ k v)) (j (ρ k w)) = B.inner (j v) (j w)
  rw [j.isIntertwining, j.isIntertwining, hB]

end Langlands.RealCoveringGroups
