import LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.TopCoefficient
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.LieGeneration

/-! # Finite generation on Taylor quotients -/

noncomputable section

open Module Polynomial Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V W u : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [LieRing u] [LieAlgebra ℂ u]
  {σ : u →ₗ⁅ℂ⁆ End ℂ V} {δ : u →ₗ⁅ℂ⁆ End ℂ W}
  {A : End ℂ V} {B : End ℂ W}
variable {J : Type*} [AddCommGroup J] [Module ℂ J]
  {τ : u →ₗ⁅ℂ⁆ End ℂ J} {T : End ℂ W}

set_option maxHeartbeats 670000 in
/-- Lifts of generators times the successive powers of the parameter suffice.

Blueprint: harish_chandra.jet_generation
-/
theorem jet_generation (hg : IsFinitelyGeneratedLieAction σ)
    (hc : ∀ Y w, T (δ Y w) = δ Y (T w)) (e : W →ₗ[ℂ] V)
    (he : Function.Surjective e) (h₀ : ∀ w, e w = 0 ↔ ∃ y, T y = w)
    (hσ : ∀ Y w, e (δ Y w) = σ Y (e w))
    (m : ℕ) (p : W →ₗ[ℂ] J) (hp : Function.Surjective p)
    (hm : ∀ w, p ((T ^ m) w) = 0) (hτ : ∀ Y w, p (δ Y w) = τ Y (p w)) :
    IsFinitelyGeneratedLieAction τ := by
  classical
  obtain ⟨s,hs,hgen⟩ := (lie_generation_iff σ).mp hg
  choose f hf using he
  let L := fun a : ℕ × V ↦ p ((T ^ a.1) (f a.2))
  refine (lie_generation_iff τ).mpr ⟨_,((Set.finite_Iio m).prod hs).image L,?_⟩
  intro U hU hY
  have hstep (r : ℕ) (hr : r < m) (ih : ∀ w, p ((T ^ (r+1)) w) ∈ U) :
      ∀ w, p ((T ^ r) w) ∈ U := by
    let R := U.comap (p.comp (T ^ r))
    have hR : R.map e = ⊤ := by
      refine hgen _ (fun v hv ↦ ⟨f v,hU ⟨(r,v),⟨hr,hv⟩,rfl⟩,hf v⟩) ?_
      rintro Y _ ⟨w,hw,rfl⟩
      refine ⟨δ Y w,?_,hσ Y w⟩
      change p ((T ^ r) (δ Y w)) ∈ U
      rw [parameter_power (hc Y),hτ]
      exact hY Y hw
    intro w
    obtain ⟨x,hx,hx'⟩ := (show e w ∈ R.map e from hR.symm ▸ Submodule.mem_top)
    obtain ⟨y,hy⟩ := (h₀ (w-x)).mp (by rw [map_sub,hx',sub_self])
    have hh : w-x ∈ R := by
      change p ((T ^ r) (w-x)) ∈ U
      rw [← hy,← End.mul_apply,← pow_succ]
      exact ih y
    exact (R.sub_mem_iff_left hx).mp hh
  have h (k : ℕ) : ∀ r, r+k=m → ∀ w, p ((T ^ r) w) ∈ U := by
    induction k with
    | zero =>
      intro r hr w
      rw [show r = m from hr,hm]
      exact U.zero_mem
    | succ k ih =>
      intro r hr
      exact hstep r (by omega) (ih (r+1) (by omega))
  refine top_unique fun v _ ↦ ?_
  obtain ⟨w,rfl⟩ := hp v
  simpa only [pow_zero,End.one_apply] using h m 0 (Nat.zero_add _) w

end Langlands.HarishChandra.Jacquet
