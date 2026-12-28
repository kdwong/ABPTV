import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.AmbientCartanWeights

/-! # Recognition of simultaneous Cartan weights in a larger algebra -/

noncomputable section

open LieAlgebra LieModule Module
open scoped Classical

namespace Langlands.HarishChandra.Jacquet

variable {s g : Type*} [LieRing s] [LieAlgebra ℂ s] [FiniteDimensional ℂ s]
  [LieRing g] [LieAlgebra ℂ g] {t : LieSubalgebra ℂ s} [t.IsCartanSubalgebra]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1450000 in
/-- A weight which is nonzero at one Cartan element is an absolute root.

Blueprint: harish_chandra.ambient_weight_root
-/
theorem ambient_weight_root (j : s →ₗ⁅ℂ⁆ g) (hin : Function.Injective j)
    (hj : ∀ X : g, ∃ Y : s, ∀ Z, ⁅X - j Y,j Z⁆ = 0)
    {X : g} (hx : X ≠ 0) {β : t → ℂ} (he : ∀ U : t, ⁅j U,X⁆ = β U • X)
    {H : t} (hn : β H ≠ 0) : ∃ α : t.root, ∀ U, β U = α.val U := by
  obtain ⟨Y,hY⟩ := hj X
  let W := (β H)⁻¹ • ⁅H.val,Y⁆
  have hw : j W = X := by
    have h : ⁅j H,X - j Y⁆ = 0 := by rw [← lie_skew,hY,neg_zero]
    rw [lie_sub,he,sub_eq_zero,← j.map_lie] at h
    unfold W
    rw [map_smul,← h,inv_smul_smul₀ hn]
  have hv : W ∈ weightSpace s β := by
    refine (mem_weightSpace β W).mpr fun U ↦ hin ?_
    change j ⁅U.val,W⁆ = _
    rw [j.map_lie,map_smul j (β U) W,hw,he]
  have hg : W ∈ genWeightSpace s β := weightSpace_le_genWeightSpace s β hv
  let α : Weight ℂ t s := ⟨β,fun hz ↦ hx (by
    rw [hz,LieSubmodule.mem_bot] at hg
    rw [← hw,hg,map_zero])⟩
  have hα : α.IsNonZero := fun h ↦ hn (congrFun h.eq H)
  exact ⟨⟨α,by simpa [LieSubalgebra.root] using hα⟩,fun _ ↦ rfl⟩

end Langlands.HarishChandra.Jacquet
