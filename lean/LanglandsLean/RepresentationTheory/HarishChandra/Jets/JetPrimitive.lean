import LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetEuler

/-! # Primitives for the commuting multiplication operators -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jet

variable {ι L U : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup U] [Module ℂ U] {S T : L →ₗ[ℂ] End ℂ U}
  {q : U} {B : L →ₗ[ℂ] Dual ℂ L}
  [Fintype ι] {e z : ι → L}
  (h : IsAffineAction S T q B) (b : IsDualPair B e z)

/-- The primitive with a fixed choice of the integration constant.

Blueprint: harish_chandra.jet_primitive
-/
def primitive (S T : L →ₗ[ℂ] End ℂ U) (e z : ι → L) : ℕ → (L →ₗ[ℂ] U) → U
  | 0, _ => 0
  | m+1, v =>
    let u := contraction S e z v
    ((m:ℂ)+1)⁻¹ • (u + primitive S T e z m (((m:ℂ)+1) • v - T.flip u))

include h b

/-- Existence and order of a simultaneous primitive.

Blueprint: harish_chandra.jet_primitive
-/
theorem IsAffineAction.primitive_spec (m : ℕ) (v : L →ₗ[ℂ] U)
    (hc : ∀ X Y, T X (v Y) = T Y (v X)) (hv : ∀ X, v X ∈ order S q m) :
    primitive S T e z m v ∈ order S q (m+1) ∧
    ∀ X, T X (primitive S T e z m v) = v X := by
  induction m generalizing v with
  | zero =>
    rw [primitive]
    exact ⟨Submodule.zero_mem _,fun X ↦ (map_zero _).trans (show v X = 0 from hv X).symm⟩
  | succ m ih =>
    let c : ℂ := (m:ℂ)+1
    let u := contraction S e z v
    let w := c • v - T.flip u
    have hw (X Y : L) : T X (w Y) = T Y (w X) := by
      change T X (c • v Y - T Y u) = T Y (c • v X - T X u)
      rw [map_sub,map_smul,map_sub,map_smul,h.commute,hc]
    obtain ⟨hp,he⟩ := ih w hw (h.correction b v hc hv)
    rw [primitive]
    refine ⟨Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ (order_mono _ _ (Nat.le_succ _) hp)),?_⟩
    · exact Submodule.sum_mem _ fun i _ ↦ apply_mem _ _ _ (hv (e i))
    · intro X
      change T X (c⁻¹ • (u + primitive S T e z m w)) = v X
      rw [map_smul,map_add,he]
      change c⁻¹ • (T X u + (c • v X - T X u)) = v X
      have hn : c ≠ 0 := by
        unfold c
        rw [← Nat.cast_succ]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      rw [add_sub_cancel,inv_smul_smul₀ hn]

end Langlands.HarishChandra.Jet
