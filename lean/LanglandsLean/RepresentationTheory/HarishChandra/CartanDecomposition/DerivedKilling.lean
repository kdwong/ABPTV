import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneKilling
import TauCeti.Algebra.Lie.Reductive.Basic

/-! # The derived ideal as the canonical complement of the centre -/

noncomputable section

open LieAlgebra Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  [Module.Finite ℂ g] [HasCentralRadical ℂ g]

/-- The Killing pairing separates the derived elements.

Blueprint: harish_chandra.derived_killing
-/
theorem derived_separation (Y : g) (hY : Y ∈ derivedSeries ℂ g 1)
    (h : ∀ X, killingForm ℂ g X Y = 0) : Y = 0 := by
  have hy : Y ∈ center ℂ g := by
    rw [← radical_eq_center]
    exact killingCompl_top_le_radical ℂ g
      ((LieIdeal.mem_killingCompl ℂ g ⊤).mpr fun X _ ↦ h X)
  have hz : Y ∈ center ℂ g ⊓ derivedSeries ℂ g 1 := ⟨hy,hY⟩
  rw [TauCeti.center_inf_derivedSeries_eq_bot ℂ g] at hz
  exact hz

/-- Represent a coordinate of the adjoint action inside the derived ideal.

Blueprint: harish_chandra.derived_killing
-/
theorem derived_functional (f : Dual ℂ (End ℂ g)) :
    ∃ Y ∈ derivedSeries ℂ g 1, ∀ X, f (ad ℂ g X) = killingForm ℂ g X Y := by
  obtain ⟨Y,hy⟩ := Orbit.ad_functional f
  obtain ⟨Z,hZ,D,hD,rfl⟩ := TauCeti.exists_mem_center_add_mem_derivedSeries ℂ g Y
  have ha : ad ℂ g Z = 0 := by
    rw [← LieHom.mem_ker,ad_ker_eq_self_module_ker,self_module_ker_eq_center]
    exact hZ
  refine ⟨D,hD,fun X ↦ ?_⟩
  have hz : killingForm ℂ g X Z = 0 := by
    change LinearMap.trace ℂ g ((ad ℂ g X).comp (ad ℂ g Z)) = 0
    rw [ha,LinearMap.comp_zero,map_zero]
  rw [hy,map_add,hz,zero_add]

omit [Module.Finite ℂ g] [HasCentralRadical ℂ g] in
/-- Stability of the derived ideal under the compact action.

Blueprint: harish_chandra.derived_killing
-/
theorem derived_compact {K : Type*} [Group K] (P : HarishChandraPair K g)
    (k : K) (Y : g) (hy : Y ∈ derivedSeries ℂ g 1) :
    P.adjoint k Y ∈ derivedSeries ℂ g 1 := by
  change Y ∈ (derivedSeries ℂ g 1).toSubmodule at hy
  change P.adjoint k Y ∈ (derivedSeries ℂ g 1).toSubmodule
  have he : (derivedSeries ℂ g 1).toSubmodule =
      Submodule.span ℂ {⁅x,y⁆ | (x : g) (y : g)} := coe_derivedSeries_one_eq ℂ g
  rw [he] at hy ⊢
  induction hy using Submodule.span_induction with
  | mem Z hz =>
    obtain ⟨X,Y,rfl⟩ := hz
    rw [P.map_lie]
    exact Submodule.subset_span ⟨_,_,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add X Y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c X _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

end Langlands.HarishChandra.Osborne
