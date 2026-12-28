import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularSpecialization

/-! # Specializing a specified family of compact intertwiners -/

noncomputable section

open Langlands.RealCoveringGroups Module Representation

namespace Langlands.HarishChandra

variable {Ω K V W E : Type*} [Group K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup E] [Module ℂ E]
  {ρ : Representation ℂ K V} {τ : Representation ℂ K W} {κ : Representation ℂ K E}

/-- The value of a specified family, tested on all scalar coefficients.

Blueprint: harish_chandra.operator_value
-/
def HasOperatorValue (R : Subalgebra ℂ (Ω → ℂ)) (S : Set Ω) (x : Ω)
    (A : Ω → ρ.IntertwiningMap τ) (T : ρ.IntertwiningMap τ) : Prop :=
  ∀ v (f : Dual ℂ W), HasRegularValue R S x (fun z ↦ f (A z v)) (f (T v))

namespace HasOperatorValue

variable {R : Subalgebra ℂ (Ω → ℂ)} {S : Set Ω} {x : Ω}
  {A : Ω → ρ.IntertwiningMap τ} {T U : ρ.IntertwiningMap τ}

/-- Restrict the family to a smaller parameter set.

Blueprint: harish_chandra.operator_value
-/
theorem restrict (h : HasOperatorValue R S x A T) {D : Set Ω} (hd : D ⊆ S) :
    HasOperatorValue R D x A T := by
  intro v f
  obtain ⟨p,hp,q,hq,hx,he,hv⟩ := h v f
  exact ⟨p,hp,q,hq,hx,fun z hz ↦ he z (hd hz),hv⟩

/-- A dense parameter set determines the value.

Blueprint: harish_chandra.operator_value
-/
theorem unique (h : HasOperatorValue R S x A T)
    (h' : HasOperatorValue R S x A U) (hd : ∀ p ∈ R, (∀ z ∈ S, p z = 0) → p x = 0) :
    T = U := by
  refine DFunLike.ext _ _ fun v ↦ sub_eq_zero.mp ?_
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro f
  rw [map_sub,(h v f).unique (h' v f) hd,sub_self]

/-- Composition can be specialized simultaneously.

Blueprint: harish_chandra.operator_value
-/
theorem comp {B : Ω → τ.IntertwiningMap κ} {D : τ.IntertwiningMap κ}
    (hB : HasOperatorValue R S x B D) (hA : HasOperatorValue R S x A T)
    {G : ComplexAffineGroup K} (hG : G.IsReductive) (hr : G.IsRational ρ)
    (ha : G.FiniteMultiplicities τ) :
    HasOperatorValue R S x (fun z ↦ (B z).comp (A z)) (D.comp T) := by
  intro v f
  obtain ⟨F,hF,he⟩ := finite_images hG ha hr v
  exact regular_pairing (fun z ↦ A z v) (fun z ↦ f.comp (B z).toLinearMap)
    (T v) (f.comp D.toLinearMap) ⟨F,hF,fun z ↦ he (A z)⟩ (hA v) (fun w ↦ hB w f)

/-- The empty product.

Blueprint: harish_chandra.operator_value
-/
theorem identity : HasOperatorValue R S x (fun _ ↦ IntertwiningMap.id ρ)
    (IntertwiningMap.id ρ) := fun _ _ ↦ HasRegularValue.const _

end HasOperatorValue

end Langlands.HarishChandra
