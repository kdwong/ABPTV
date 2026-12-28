import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.SeparatingPositive
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RelativeWeights

/-! # A grading whose group centralizer fixes the full split subspace -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Parabolic.HasRelativeWeights

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V I K g : Type*} [AddCommGroup V] [Module ℝ V] [Finite I]
  [Group K] [LieRing g] [LieAlgebra ℂ g] [HasCentralRadical ℂ g]
  {D : V →ₗ[ℝ] g} {γ : I → Dual ℝ V}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 2400000 in
/-- A generic grading in the original chamber has the required full stabilizer.

Blueprint: harish_chandra.separating_grading
-/
theorem separating_grading (h : HasRelativeWeights D γ) (P : HarishChandraPair K g)
    (hd : ∀ v, D v ∈ derivedSeries ℂ g 1) (o : V) (ho : ∀ i, 0 < γ i o) :
    ∃ x, (∀ i, 0 < γ i x) ∧ ∀ k, P.adjoint k (D x) = D x →
      ∀ v, P.adjoint k (D v) = D v := by
  classical
  have := P.finite
  let U := {X : g | ∃ f : Dual ℝ V, ∀ v, ⁅D v,X⁆ = (f v : ℂ) • X}
  have hu : ⊤ ≤ Submodule.span ℂ U := le_trans h
    (Submodule.span_mono fun _ ⟨f,_,hf⟩ ↦ ⟨f,hf⟩)
  obtain ⟨R,hr,_,he,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℂ U
  choose f hf using fun i : R ↦ show ∃ f : Dual ℝ V,
    ∀ v, ⁅D v,i.val⁆ = (f v : ℂ) • i.val from hr i.property
  have ht := hu.trans he.ge
  obtain ⟨x,hx,hs⟩ := separating_positive γ o ho f
  refine ⟨x,hx,fun k hk v ↦ ?_⟩
  let B := fun (X : g) (z : ℂ) ↦ ∃ i : R, i.val = X ∧ (f i x : ℂ) = z
  have hb : ⊤ ≤ Submodule.span ℂ {X : g | ∃ z : ℂ, B X z ∧ ad ℂ g (D x) X = z • X} := by
    refine ht.trans (Submodule.span_mono fun X hX ↦ ?_)
    let i : R := ⟨X,hX⟩
    exact ⟨_,⟨i,rfl,rfl⟩,hf i x⟩
  have hl (i : R) : (ad ℂ g (D x)).eigenspace (f i x : ℂ) ≤
      (ad ℂ g (D v)).eigenspace (f i v : ℂ) := by
    refine select_eigenspace _ B hb _ _ ?_
    rintro _ ⟨j,rfl,hj⟩ _
    rw [← hs j i (Complex.ofReal_injective hj)]
    exact End.mem_eigenspace_iff.mpr (hf j v)
  let φ : g →ₗ⁅ℂ⁆ g := ⟨P.adjoint k, fun {_ _} ↦ P.map_lie k _ _⟩
  have hz : ⊤ ≤ LinearMap.ker ((ad ℂ g (P.adjoint k (D v) - D v)).comp (P.adjoint k)) := by
    refine ht.trans (Submodule.span_le.mpr fun X hX ↦ ?_)
    let i : R := ⟨X,hX⟩
    have hm : P.adjoint k i.val ∈ (ad ℂ g (D x)).eigenspace (f i x : ℂ) := by
      apply End.mem_eigenspace_iff.mpr
      have ha := congrArg (P.adjoint k) (hf i x)
      rwa [P.map_lie,hk,map_smul] at ha
    have ha : ⁅D v,P.adjoint k i.val⁆ = (f i v : ℂ) • P.adjoint k i.val :=
      End.mem_eigenspace_iff.mp (hl i hm)
    change ⁅P.adjoint k (D v) - D v,P.adjoint k i.val⁆ = 0
    rw [sub_lie,← P.map_lie,hf i v,map_smul,ha,sub_self]
  have hm : P.adjoint k (D v) - D v ∈ center ℂ g ⊓ derivedSeries ℂ g 1 := by
    refine ⟨fun X ↦ ?_,(derivedSeries ℂ g 1).sub_mem
      (LieIdeal.derivedSeries_map_le (f := φ) 1 (LieIdeal.mem_map (hd v))) (hd v)⟩
    have ha : ⁅P.adjoint k (D v) - D v,P.adjoint k (P.adjoint k⁻¹ X)⁆ = 0 :=
      hz (show P.adjoint k⁻¹ X ∈ (⊤ : Submodule ℂ g) from Submodule.mem_top)
    rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply] at ha
    rw [← lie_skew,ha,neg_zero]
  rw [TauCeti.center_inf_derivedSeries_eq_bot ℂ g,LieSubmodule.mem_bot,sub_eq_zero] at hm
  exact hm

end Langlands.HarishChandra.Parabolic.HasRelativeWeights
