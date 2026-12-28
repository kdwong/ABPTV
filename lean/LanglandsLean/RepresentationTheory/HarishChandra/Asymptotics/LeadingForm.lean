import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WeakIntegral
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.Contragredient
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.ParabolicCovariance

/-! # Representing the leading coefficient in the inducing module -/

noncomputable section

open Langlands.RealCoveringGroups Representation LieAlgebra

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p l g V E : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V} (h : IsGKModule P ρ σ)
  (i : H →* K) (j : p →ₗ⁅ℂ⁆ g)
  (r : p →ₗ⁅ℂ⁆ l) (t : l →ₗ⁅ℂ⁆ p) (ν : LieCharacter ℂ l)
  (τ : Representation ℂ H E) (d : l →ₗ⁅ℂ⁆ Module.End ℂ E)
  [(joint τ d).IsIrreducible]

set_option quotPrecheck false
local notation "F" => (finitePart ρ.dual).toSubmodule
local notation "D" => action r ν d
local notation "M" => (joint τ (action r ν d))
local notation "X" => (joint ρ σ)
local notation "J" => (inclusion i j)


private theorem locally_finite_comp {π : Representation ℂ K V} (h : IsLocallyFinite π)
    (i : H →* K) : IsLocallyFinite (π.comp i) := by
  intro v
  obtain ⟨S, hv, hs⟩ := h v
  exact ⟨⟨S.toSubmodule, fun k ↦ S.apply_mem_toSubmodule (i k)⟩, hv, hs⟩

variable {G : ComplexAffineGroup H}

include h in
set_option maxHeartbeats 600000 in
/-- Realization of an equivariant bilinear form in an admissible
inducing representation.

Blueprint: harish_chandra.leading_form
-/
theorem leading_represented
    (hi : ∀ f, P.group.Regular f → G.Regular (f ∘ i))
    (hG : G.IsReductive) (hτ : G.IsRational τ) (ha : G.FiniteMultiplicities τ)
    (e : F →ₗ[ℂ] Module.Dual ℂ E)
    (hk : ∀ k f x, e (dual ρ (i k)⁻¹ f) x = e f (τ k x))
    (L : V →ₗ[ℂ] Module.Dual ℂ F)
    (hK : ∀ k v f, L (ρ (i k) v) f = L v (dual ρ (i k)⁻¹ f))
    (hz : ∀ f, e f = 0 → ∀ v, L v f = 0) : ∀ v, ∃ x, ∀ f, e f x = L v f := by
  let η : Representation ℂ H F := (HarishChandra.dual ρ).comp i
  let q : τ.IntertwiningMap η.dual :=
    ⟨e.flip, fun k ↦ LinearMap.ext fun x ↦ LinearMap.ext fun f ↦ by
      change e f (τ k x) = e (dual ρ (i k⁻¹) f) x
      rw [map_inv, hk]⟩
  let p : IntertwiningMap (ρ.comp i) η.dual :=
    ⟨L, fun k ↦ LinearMap.ext fun v ↦ LinearMap.ext fun f ↦ by
      change L (ρ (i k) v) f = L v (dual ρ (i k⁻¹) f)
      rw [map_inv, hK]⟩
  have hr : G.IsRational (ρ.comp i) :=
    ⟨locally_finite_comp h.1.1 i, fun x f ↦ hi _ (h.1.2 x f)⟩
  have hη : IsLocallyFinite η := locally_finite_comp (rational_dual h.1).1 i
  have h0 (f : F) (hf : ∀ x, q x f = 0) (v : V) : p v f = 0 := hz f (LinearMap.ext hf) v
  intro v
  obtain ⟨x, hx⟩ := weakly_represented hG hτ ha hr hη q p h0 v
  exact ⟨x, fun f ↦ LinearMap.congr_fun hx f⟩

set_option maxHeartbeats 950000 in
/-- A nonzero leading form with the Levi symmetries and annihilated
by the opposite radical yields the opposite parabolic functional.

Blueprint: harish_chandra.leading_form
-/
theorem leading_functional (ht : ∀ Z, r (t Z) = Z) (a : p)
    (hs : LinearMap.ker r.toLinearMap ≤ Submodule.span ℂ
      {Y : p | r Y = 0 ∧ ∃ c : ℝ, c < 0 ∧ ⁅a, Y⁆ = (c : ℂ) • Y})
    (e : F →ₗ[ℂ] Module.Dual ℂ E)
    (hk : ∀ k f x, e (dual ρ (i k)⁻¹ f) x = e f (τ k x))
    (hd : ∀ Z f x, e (-(dualLie h (j (t Z)) f)) x = e f (D (t Z) x))
    (L : V →ₗ[ℂ] Module.Dual ℂ F)
    (hK : ∀ k v f, L (ρ (i k) v) f = L v (dual ρ (i k)⁻¹ f))
    (hL : ∀ Z v f, L (σ (j (t Z)) v) f = L v (-(dualLie h (j (t Z)) f)))
    (hN : ∀ Y, r Y = 0 → ∀ z : ℝ, z < 0 → ⁅a, Y⁆ = (z : ℂ) • Y →
      ∀ v f, L (σ (j Y) v) f = 0)
    (hw : ∀ v, ∃ x, ∀ f, e f x = L v f)
    (hne : ∃ v f, L v f ≠ 0) :
    ∃! β : IntertwiningMap ((X).comp J) M, β ≠ 0 ∧ ∀ v f, e f (β v) = L v f := by
  choose u hu using hw
  obtain ⟨v₀, f₀, hne⟩ := hne
  have h₀ : e f₀ (u v₀) ≠ 0 := (hu v₀ f₀).symm ▸ hne
  have he : ∀ {x y : E}, (∀ f, e f x = e f y) → x = y :=
    fun {_ _} ↦ separates r t ν τ d ht e ⟨f₀, _, h₀⟩
      (fun k f ↦ ⟨_, fun x ↦ (hk k f x).symm⟩) (fun Z f ↦ ⟨_, fun x ↦ (hd Z f x).symm⟩)
  let b : V →ₗ[ℂ] E := {
    toFun := u
    map_add' := fun v w ↦ he fun f ↦ by
      rw [map_add, hu, hu, hu, map_add, LinearMap.add_apply]
    map_smul' := fun c v ↦ he fun f ↦ by
      rw [RingHom.id_apply, map_smul, hu, hu, map_smul, LinearMap.smul_apply] }
  have hb (v : V) (f : F) : e f (b v) = L v f := hu v f
  let β := oppositeHom r t ν τ d i j ht a hs b
    (fun k v ↦ he fun f ↦ by rw [← hk, hb, hb, hK])
    (fun Z v ↦ he fun f ↦ by rw [← hd, hb, hb, hL])
    (fun Y hY z hz hZ v ↦ he fun f ↦ by rw [hb, hN Y hY z hz hZ, map_zero])
  have hβ (v : V) (f : F) : e f (β v) = L v f := hu v f
  refine ⟨β, ⟨fun hz ↦ hne ?_, hβ⟩, fun β' hβ' ↦
    DFunLike.ext _ _ fun v ↦ he fun f ↦ (hβ'.2 v f).trans (hβ v f).symm⟩
  rw [← hβ, hz]
  exact map_zero _

end Langlands.HarishChandra.Parabolic
