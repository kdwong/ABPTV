import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.DerivedKilling

/-! # The grading stabilizer in the complex compact group -/

noncomputable section

open LieAlgebra Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Osborne

variable {g s : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing s] [LieAlgebra ℂ s]
  [Module.Finite ℂ s] [IsKilling ℂ s]

/-- The image of a semisimple Lie algebra lies in the derived ideal.

Blueprint: harish_chandra.grading_stabilizer
-/
theorem semisimple_image (j : s →ₗ⁅ℂ⁆ g) (X : s) : j X ∈ derivedSeries ℂ g 1 := by
  have : HasCentralRadical ℂ s :=
    hasCentralRadical_of_radical_le ℂ _ (by rw [radical_eq_bot]; exact bot_le)
  obtain ⟨Z,hZ,Y,hY,rfl⟩ := TauCeti.exists_mem_center_add_mem_derivedSeries ℂ s X
  rw [center_eq_bot,LieSubmodule.mem_bot] at hZ
  rw [hZ,zero_add]
  change Y ∈ (derivedSeries ℂ s 1).toSubmodule at hY
  change j Y ∈ (derivedSeries ℂ g 1).toSubmodule
  have h₁ : (derivedSeries ℂ s 1).toSubmodule =
      Submodule.span ℂ {⁅x,y⁆ | (x : s) (y : s)} := coe_derivedSeries_one_eq ℂ s
  have h₂ : (derivedSeries ℂ g 1).toSubmodule =
      Submodule.span ℂ {⁅x,y⁆ | (x : g) (y : g)} := coe_derivedSeries_one_eq ℂ g
  rw [h₁] at hY
  rw [h₂]
  induction hY using Submodule.span_induction with
  | mem Z hz =>
    obtain ⟨X,Y,rfl⟩ := hz
    rw [j.map_lie]
    exact Submodule.subset_span ⟨_,_,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add X Y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c X _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

variable {K : Type*} [Group K] [HasCentralRadical ℂ g]

/-- For derived elements the Killing functional has the same stabilizer.

Blueprint: harish_chandra.grading_stabilizer
-/
theorem killing_stabilizer (P : HarishChandraPair K g) (k : K)
    (a : g) (ha : a ∈ derivedSeries ℂ g 1) :
    (∀ X, killingForm ℂ g a (P.adjoint k X) = killingForm ℂ g a X) ↔
      P.adjoint k a = a := by
  have := P.finite
  have hi : P.adjoint k⁻¹ a = a ↔ P.adjoint k a = a := by
    constructor
    · intro h
      have he := congrArg (P.adjoint k) h
      rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply] at he
      exact he.symm
    intro h
    have he := congrArg (P.adjoint k⁻¹) h
    rw [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply] at he
    exact he.symm
  rw [← hi]
  constructor
  · intro h
    refine sub_eq_zero.mp (derived_separation _
      ((derivedSeries ℂ g 1).sub_mem (derived_compact P k⁻¹ a ha) ha) fun X ↦ ?_)
    rw [map_sub,sub_eq_zero]
    exact (LieModule.traceForm_comm ℂ g g X _).trans
      (((killing_transport P k a X).symm.trans (h X)).trans (LieModule.traceForm_comm ℂ g g _ X))
  intro h X
  rw [killing_transport,h]

end Langlands.HarishChandra.Osborne
