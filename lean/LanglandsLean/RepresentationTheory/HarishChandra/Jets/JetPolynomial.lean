import LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.TopCoefficient
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.PowersMorphism
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.LieGeneration

/-! # Annihilators of the first quotient on Taylor coefficients -/

noncomputable section

open Module Polynomial Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V W u : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [LieRing u] [LieAlgebra ℂ u]
  {σ : u →ₗ⁅ℂ⁆ End ℂ V} {δ : u →ₗ⁅ℂ⁆ End ℂ W}
  {A : End ℂ V} {B : End ℂ W}
variable {J : Type*} [AddCommGroup J] [Module ℂ J]
  {τ : u →ₗ⁅ℂ⁆ End ℂ J} {T : End ℂ W} {D : End ℂ J}

set_option maxHeartbeats 770000 in
/-- Raising the annihilator to the length of the Taylor quotient preserves its roots.

Blueprint: harish_chandra.jet_polynomial
-/
theorem jet_polynomial (hb : ∀ w ∈ power (Set.range δ) 1, B w ∈ power (Set.range δ) 1)
    (hδ : ∀ Y w, T (δ Y w) = δ Y (T w))
    (hc : ∀ w, T (B w) = B (T w)) (e : W →ₗ[ℂ] V)
    (he : Function.Surjective e) (h₀ : ∀ w, e w = 0 ↔ ∃ y, T y = w)
    (hσ : ∀ Y w, e (δ Y w) = σ Y (e w)) (hA : ∀ w, e (B w) = A (e w))
    (m : ℕ) (p : W →ₗ[ℂ] J) (hp : Function.Surjective p)
    (hm : ∀ w, p ((T ^ m) w) = 0) (hτ : ∀ Y w, p (δ Y w) = τ Y (p w))
    (hD : ∀ w, p (B w) = D (p w))
    {q : Polynomial ℂ} (hq : ∀ v, aeval A q v ∈ power (Set.range σ) 1) (x : J) :
    aeval D (q ^ m) x ∈ power (Set.range τ) 1 := by
  let L := power (Set.range δ) 1
  have h₁ (v : W) : ∃ u ∈ L, ∃ w, aeval B q v = u + T w := by
    have h : e (aeval B q v) ∈ (power (Set.range δ) 1).map e := by
      rw [polynomial_intertwine hA,map_power_eq hσ he]
      exact hq _
    obtain ⟨u,hu,he'⟩ := h
    obtain ⟨w,hw⟩ := (h₀ (aeval B q v - u)).mp (by rw [map_sub,he',sub_self])
    exact ⟨u,hu,w,by rw [hw,add_sub_cancel]⟩
  have h (v : W) (r : ℕ) : ∃ u ∈ L, ∃ w, aeval B (q ^ r) v = u + (T ^ r) w := by
    induction r with
    | zero => exact ⟨0,L.zero_mem,v,by rw [pow_zero,pow_zero,map_one,zero_add]⟩
    | succ r ih =>
      obtain ⟨u,hu,w,hw⟩ := ih
      obtain ⟨a,ha,y,hy⟩ := h₁ w
      have hT (x) : (T ^ r) (B x) = B ((T ^ r) x) := parameter_power hc r x
      have ha' : (T ^ r) a ∈ L := map_power_range_le (X := δ) (Y := δ)
        (f := T ^ r) (fun Y ↦ parameter_power (show ∀ w, T (δ Y w) = δ Y (T w) from hδ Y) r)
        1 (Submodule.mem_map_of_mem ha)
      refine ⟨_,L.add_mem (polynomial_mem hb q _ hu) ha',y,?_⟩
      rw [pow_succ' q,map_mul,End.mul_apply,hw,map_add,← polynomial_intertwine hT,
        hy,map_add,add_assoc,pow_succ,End.mul_apply]
  obtain ⟨w,rfl⟩ := hp x
  obtain ⟨u,hu,y,hy⟩ := h w m
  rw [← polynomial_intertwine hD,hy,map_add,hm,add_zero]
  exact map_power_range_le hτ 1 (Submodule.mem_map_of_mem hu)

end Langlands.HarishChandra.Jacquet
