import LanglandsLean.RepresentationTheory.HarishChandra.Modules.HarishChandraModules

/-! # A regular Cartan element and its commuting translates -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]

/-- A compact element taking a regular element to a commuting one preserves the split subspace.

Blueprint: harish_chandra.split_normalizer
-/
theorem normalizes_of_commuting (P : HarishChandraPair K g)
    {s t : Submodule ℂ g} (hst : t ≤ s)
    (ht : ∀ x ∈ t, ∀ y ∈ t, ⁅x,y⁆ = 0)
    {a : g} (ha : a ∈ t) (hc : ∀ y ∈ s, ⁅y,a⁆ = 0 → y ∈ t)
    (k : K) (hk : ∀ z ∈ s, P.adjoint k z ∈ s) (hy : ∀ z ∈ s, P.adjoint k⁻¹ z ∈ s)
    (he : ⁅P.adjoint k⁻¹ a,a⁆ = 0) : ∀ z ∈ t, P.adjoint k z ∈ t := by
  intro z hz
  refine hc _ (hk _ (hst hz)) ?_
  have h := congrArg (P.adjoint k) (ht z hz _ (hc _ (hy a (hst ha)) he))
  rw [P.map_lie,map_zero,← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,
    Module.End.one_apply] at h
  exact h

end Langlands.HarishChandra.Jacquet
