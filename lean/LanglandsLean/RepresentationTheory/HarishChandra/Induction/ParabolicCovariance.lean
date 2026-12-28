import LanglandsLean.RepresentationTheory.HarishChandra.Induction.NormalizedInduction

/-! # Equivariance on a Levi and contracted root spaces -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Representation

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p l g V F E : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup F] [Module ℂ F]
  (r : p →ₗ⁅ℂ⁆ l) (t : l →ₗ⁅ℂ⁆ p) (ν : LieCharacter ℂ l)
  (τ : Representation ℂ H E) (d : l →ₗ⁅ℂ⁆ Module.End ℂ E)

/-- Separation by a nonzero family of functionals stable under transposes
on the Levi. No finite-dimensionality of E is required.

Blueprint: harish_chandra.parabolic_covariance
-/
theorem separates [(joint τ d).IsIrreducible] (ht : ∀ Z, r (t Z) = Z)
    (e : F →ₗ[ℂ] Module.Dual ℂ E) (hne : ∃ f x, e f x ≠ 0)
    (hk : ∀ k f, ∃ f', ∀ x, e f (τ k x) = e f' x)
    (hd : ∀ Z f, ∃ f', ∀ x, e f (action r ν d (t Z) x) = e f' x)
    {x y : E} (he : ∀ f, e f x = e f y) : x = y := by
  let S := LinearMap.ker e.flip
  have hS (v : E) : v ∈ S ↔ ∀ f, e f v = 0 :=
    ⟨fun h f ↦ LinearMap.congr_fun (show e.flip v = 0 from h) f, fun h ↦ LinearMap.ext h⟩
  have hK (k : H) : S ≤ S.comap (τ k) := by
    intro v hv
    refine (hS _).mpr fun f ↦ ?_
    obtain ⟨a, ha⟩ := hk k f
    exact (ha v).trans ((hS v).mp hv a)
  have hL (Z : l) : S ≤ S.comap (d Z) := by
    intro v hv
    have hw : d Z v + (ν Z + halfTrace r (t Z)) • v ∈ S := by
      have h : action r ν d (t Z) v ∈ S := by
        refine (hS _).mpr fun f ↦ ?_
        obtain ⟨a, ha⟩ := hd Z f
        exact (ha v).trans ((hS v).mp hv a)
      simpa only [action, LieHom.coe_mk, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.id_apply, ht] using h
    exact (S.add_mem_iff_left (S.smul_mem _ hv)).mp hw
  rcases eq_bot_or_eq_top (stable S hK hL) with h | h
  · have hh : x - y ∈ stable S hK hL :=
      (hS _).mpr fun f ↦ by rw [map_sub, he, sub_self]
    rw [h] at hh
    exact sub_eq_zero.mp hh
  · obtain ⟨f, v, hv⟩ := hne
    exact (hv ((hS v).mp (show v ∈ stable S hK hL from h.symm ▸ Submodule.mem_top) f)).elim

/-- The half-density character vanishes on every nonzero weight space.

Blueprint: harish_chandra.parabolic_covariance
-/
theorem contracting_action (a Y : p) (hy : r Y = 0) {c : ℝ} (hc : c < 0)
    (he : ⁅a, Y⁆ = (c : ℂ) • Y) : action r ν d Y = 0 := by
  have hz := lieCharacter_apply_lie (halfTrace r) a Y
  rw [he, map_smul, smul_eq_mul] at hz
  have hn : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne
  have ht : halfTrace r Y = 0 := (mul_eq_zero.mp hz).resolve_left hn
  simp [action, hy, ht]

variable (i : H →* K) (j : p →ₗ⁅ℂ⁆ g) {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- The full intertwining property follows from the Levi identities
and vanishing on a spanning family of negative root spaces.

Blueprint: harish_chandra.parabolic_covariance
-/
def oppositeHom (ht : ∀ Z, r (t Z) = Z) (a : p)
    (hs : LinearMap.ker r.toLinearMap ≤ Submodule.span ℂ
      {Y : p | r Y = 0 ∧ ∃ c : ℝ, c < 0 ∧ ⁅a, Y⁆ = (c : ℂ) • Y})
    (β : V →ₗ[ℂ] E) (hk : ∀ k v, β (ρ (i k) v) = τ k (β v))
    (hl : ∀ Z v, β (σ (j (t Z)) v) = action r ν d (t Z) (β v))
    (hn : ∀ Y, r Y = 0 → ∀ c : ℝ, c < 0 → ⁅a, Y⁆ = (c : ℂ) • Y →
      ∀ v, β (σ (j Y) v) = 0) :
    IntertwiningMap ((joint ρ σ).comp (inclusion i j)) (joint τ (action r ν d)) := by
  have hY (Y : p) (v : V) : β (σ (j Y) v) = action r ν d Y (β v) := by
    have hu : Y - t (r Y) ∈ LinearMap.ker r.toLinearMap := by
      change r (Y - t (r Y)) = 0
      rw [map_sub, ht, sub_self]
    have he : β (σ (j (Y - t (r Y))) v) = action r ν d (Y - t (r Y)) (β v) := by
      generalize Y - t (r Y) = u at hu ⊢
      replace hu := hs hu
      induction hu using Submodule.span_induction with
      | mem X h =>
        obtain ⟨hx, c, hc, he⟩ := h
        rw [hn X hx c hc he, contracting_action r ν d a X hx hc he, LinearMap.zero_apply]
      | zero => simp
      | add x y _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
      | smul c x _ h => simp only [map_smul, LinearMap.smul_apply, h]
    rw [map_sub, map_sub, LinearMap.sub_apply, map_sub, hl, map_sub, LinearMap.sub_apply] at he
    exact sub_left_inj.mp he
  refine ⟨β, fun w ↦ LinearMap.ext fun v ↦ ?_⟩
  simp only [LinearMap.comp_apply]
  induction w using FreeMonoid.inductionOn generalizing v with
  | one => simp
  | of u =>
    cases u with
    | inl k => exact hk k v
    | inr Y => exact hY Y v
  | mul u w hu hw => rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hu, hw]

end Langlands.HarishChandra.Parabolic
