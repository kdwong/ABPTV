import LanglandsLean.RepresentationTheory.HarishChandra.Families.RegularSpan

/-! # The first two orders in the parameter of a relative eigenform -/

noncomputable section

open Module

namespace Langlands.HarishChandra

variable {V M ι : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M]
  {φ : V →ₗ[ℂ] M} {T : End ℂ M}
  {U S : Submodule ℂ V} {b : Set ι}
  {R : Submodule ℂ M} {L D : ι → End ℂ V}

  (hb : ∀ X, ∃ Y ∈ b, L X = L Y)

include hb

/-- The first reduction factors through the evaluation quotient.

Blueprint: harish_chandra.vanishing_reduction
-/
theorem first_order_image
    (hL : ∀ B : Submodule ℂ V, (∀ X v, L X v ∈ B) → U ≤ B)
    (hr : ∀ v, φ v ∈ R)
    (he : ∀ Y ∈ b, ∃ c : ℂ, ∀ v, φ (L Y v) + T (φ ((D Y - c • 1) v)) ∈ R.map T) :
    U ≤ (R.map T).comap φ := by
  apply hL
  intro X v
  obtain ⟨Y,hY,hXY⟩ := hb X
  obtain ⟨c,hc⟩ := he Y hY
  change φ (L X v) ∈ R.map T
  rw [hXY]
  have hm := (R.map T).sub_mem (hc v) (Submodule.mem_map_of_mem (hr ((D Y - c • 1) v)))
  rw [add_sub_cancel_right] at hm
  exact hm

/-- Applied to the kernel of evaluation, all centered multipliers
have scalar values of order at least two.

Blueprint: harish_chandra.vanishing_reduction
-/
theorem second_order_image
    (hD : ∀ Y ∈ b, U ≤ U.comap (D Y))
    (h₁ : U ≤ (R.map T).comap φ)
    (hu : ∀ Y ∈ b, ∃ c : ℂ, ∀ v ∈ U, φ (L Y v) + T (φ ((D Y - c • 1) v)) = 0) :
    ∀ X v, v ∈ U → φ (L X v) ∈ (R.map T).map T := by
  intro X v hv
  obtain ⟨Y,hY,hXY⟩ := hb X
  obtain ⟨c,hc⟩ := hu Y hY
  have hx : (D Y - c • 1) v ∈ U := U.sub_mem (hD Y hY hv) (U.smul_mem c hv)
  rw [hXY,eq_neg_of_add_eq_zero_left (hc v hv)]
  exact Submodule.neg_mem _ (Submodule.mem_map_of_mem (h₁ hx))

/-- A quadratic direction recovers the order of the differential,
and a spanning set of such images suffices.

Blueprint: harish_chandra.vanishing_reduction
-/
theorem vanishing_reduction (ht : Function.Injective T)
    (hL : ∀ B : Submodule ℂ V, (∀ X v, L X v ∈ B) → U ≤ B)
    (hD : ∀ Y ∈ b, U ≤ U.comap (D Y))
    (hr : ∀ v, φ v ∈ R)
    (he : ∀ Y ∈ b, ∃ c : ℂ, ∀ v, φ (L Y v) + T (φ ((D Y - c • 1) v)) ∈ R.map T)
    (hu : ∀ Y ∈ b, ∃ c : ℂ, ∀ v ∈ U, φ (L Y v) + T (φ ((D Y - c • 1) v)) = 0)
    {J : Set ι} (hq : ∀ B : Submodule ℂ V, (∀ X v, v ∈ U → L X v ∈ B) →
      ∀ X ∈ J, ∀ v, L X v ∈ B)
    {A : Submodule ℂ V}
    (ha : ∀ X ∈ J, ∀ v ∈ A, φ (L X v) + T (φ (D X v)) = 0)
    (hs : ∀ B : Submodule ℂ V, U ≤ B → (∀ X ∈ J, ∀ v ∈ A, D X v ∈ B) →
      LinearMap.ker φ ≤ B → B = ⊤) :
    LinearMap.range φ ≤ R.map T := by
  have h₁ := first_order_image hb hL hr he
  have h₂ := hq (((R.map T).map T).comap φ) (second_order_image hb hD h₁ hu)
  have heq : (R.map T).comap φ = ⊤ := by
    apply hs _ h₁
    · intro X hX v hv
      have hw : T (φ (D X v)) ∈ (R.map T).map T := by
        rw [eq_neg_of_add_eq_zero_right (ha X hX v hv)]
        exact Submodule.neg_mem _ (h₂ X hX v)
      obtain ⟨w,hw,hwe⟩ := hw
      exact show φ (D X v) ∈ R.map T from ht hwe ▸ hw
    intro v hv
    exact show φ v ∈ R.map T from (LinearMap.mem_ker.mp hv).symm ▸ (R.map T).zero_mem
  rintro _ ⟨v,rfl⟩
  exact show v ∈ (R.map T).comap φ from heq.symm ▸ Submodule.mem_top

end Langlands.HarishChandra
