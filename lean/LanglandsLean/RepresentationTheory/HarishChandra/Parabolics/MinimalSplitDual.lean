import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalSplitKilling
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The dual of the split component of a minimal Levi -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K C g m I : Type*} [Group K] [Group C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
  {P : HarishChandraPair K g} {M : HarishChandraPair C m}
  {e : PairEmbedding M P} {Y : I → m}

set_option quotPrecheck false
local notation "S₀" => Submodule.span ℂ (Set.range Y)

/-- Every restriction to the split summand is given by the Killing form.

Blueprint: harish_chandra.minimal_split_dual
-/
theorem minimal_split_dual (h : ∀ z : S₀, (∀ y, killingForm ℂ g (e.b z.val) (e.b (Y y)) = 0) →
    z = 0) (f : Dual ℂ m) : ∃ z : S₀, ∀ y,
    killingForm ℂ g (e.b z.val) (e.b (Y y)) = f (Y y) := by
  have := M.finite
  let J := e.b.toLinearMap.comp (S₀).subtype
  let F : S₀ →ₗ[ℂ] Dual ℂ (S₀) := (killingForm ℂ g).comp J J
  let v (y : I) : S₀ := ⟨Y y,Submodule.subset_span (Set.mem_range_self _)⟩
  have hi : Function.Injective F := (injective_iff_map_eq_zero F).mpr fun z hz ↦
    h z fun y ↦ LinearMap.congr_fun hz (v y)
  have hs : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hi
  obtain ⟨x,hx⟩ := hs (f.comp (S₀).subtype)
  exact ⟨x,fun y ↦ LinearMap.congr_fun hx (v y)⟩

end Langlands.HarishChandra.Parabolic
