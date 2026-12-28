import LanglandsLean.RepresentationTheory.HarishChandra.Families.RationalTransition

/-! # Regularity of a reverse operator -/

noncomputable section

open Langlands.RealCoveringGroups Module Representation

namespace Langlands.HarishChandra

variable {Ω K V W : Type*} [Group K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {τ : Representation ℂ K W}


namespace HasOperatorValue

/-- Equality on the parameter set suffices.

Blueprint: harish_chandra.regular_inverse
-/
theorem congr {R : Subalgebra ℂ (Ω → ℂ)} {S : Set Ω} {x : Ω}
    {A B : Ω → ρ.IntertwiningMap τ} {T : ρ.IntertwiningMap τ}
    (h : HasOperatorValue R S x A T) (he : ∀ z ∈ S, ∀ v, A z v = B z v) :
    HasOperatorValue R S x B T :=
  fun v f ↦ (h v f).congr fun z hz ↦ congrArg f (he z hz v)

variable {R : Subalgebra ℂ (Ω → ℂ)} {x : Ω} {S : Set Ω} {G : ComplexAffineGroup K}
  {A : Ω → ρ.IntertwiningMap τ} {T : ρ.IntertwiningMap τ}
  {B : Ω → τ.IntertwiningMap ρ}

set_option maxHeartbeats 780000 in
/-- A reverse operator admits a regular value precisely if the
forward value is invertible.

Blueprint: harish_chandra.regular_inverse
-/
theorem inverse_iff (h : HasOperatorValue R S x A T)
    (hG : G.IsReductive) (hr : G.IsRational ρ) (ht : G.IsRational τ)
    (hv : G.FiniteMultiplicities ρ) (hw : G.FiniteMultiplicities τ)
    (hs : ∀ p ∈ R, (∀ z ∈ S, p z = 0) → p x = 0)
    (hl : ∀ z ∈ S, ∀ v, B z (A z v) = v)
    (hr' : ∀ z ∈ S, ∀ w, A z (B z w) = w) :
    (∃ U, HasOperatorValue R S x B U) ↔ Function.Bijective T := by
  constructor
  · rintro ⟨U,hU⟩
    have h₁ : HasOperatorValue R S x (fun _ ↦ IntertwiningMap.id ρ) (U.comp T) :=
      (hU.comp h hG hr hw).congr hl
    have h₂ : HasOperatorValue R S x (fun _ ↦ IntertwiningMap.id τ) (T.comp U) :=
      (h.comp hU hG ht hv).congr hr'
    have e : Function.LeftInverse U T :=
      fun v ↦ DFunLike.congr_fun (h₁.unique identity hs) v
    have e' : Function.RightInverse U T :=
      fun w ↦ DFunLike.congr_fun (h₂.unique identity hs) w
    exact ⟨e.injective,e'.surjective⟩
  · intro hb
    let e := T.ofBijective hb
    have h₀ : HasOperatorValue R S x (fun _ ↦ IntertwiningMap.id ρ) (IntertwiningMap.id ρ) :=
      identity
    exact ⟨e.symm.toIntertwiningMap,h.regular_transition h₀ hG ht hv hr'
      e.symm.toIntertwiningMap hb.1 e.apply_symm_apply⟩

end HasOperatorValue

end Langlands.HarishChandra
