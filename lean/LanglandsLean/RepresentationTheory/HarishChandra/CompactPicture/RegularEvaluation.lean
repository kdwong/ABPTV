import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularSpecialization

/-! # Regularity detected by the translates of evaluation -/

noncomputable section

open Langlands.RealCoveringGroups Representation Module

namespace Langlands.HarishChandra

variable {Ω V W E K : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup E] [Module ℂ E] {R : Subalgebra ℂ (Ω → ℂ)} {S : Set Ω} {x : Ω}

/-- A separating family suffices to test regularity on a finite span.

Blueprint: harish_chandra.regular_evaluation
-/
theorem regular_of_separating (v : Ω → W) (w : W)
    (h : ∃ U : Submodule ℂ W, Module.Finite ℂ U ∧ ∀ z, v z ∈ U)
    (t : Set (Dual ℂ W)) (ht : ∀ y, (∀ f ∈ t, f y = 0) → y = 0)
    (hv : ∀ f ∈ t, HasRegularValue R S x (fun z ↦ f (v z)) (f w))
    (f : Dual ℂ W) : HasRegularValue R S x (fun z ↦ f (v z)) (f w) := by
  classical
  obtain ⟨U,hU,hu⟩ := h
  let D := U ⊔ Submodule.span ℂ {w}
  have : Module.Finite ℂ D := by unfold D; infer_instance
  let u (z : Ω) : D := ⟨v z,Submodule.mem_sup_left (hu z)⟩
  let b : D := ⟨w,Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))⟩
  let r := fun f : Dual ℂ W ↦ f.comp D.subtype
  have hall : Submodule.span ℂ (r '' t) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro y hy
    by_contra! h
    apply hy
    exact Subtype.ext (ht y fun l hl ↦ h _ (Set.mem_image_of_mem r hl))
  have hc (l : Dual ℂ D) (hl : l ∈ Submodule.span ℂ (r '' t)) :
      HasRegularValue R S x (fun z ↦ l (u z)) (l b) := by
    induction hl using Submodule.span_induction with
    | mem g h =>
      obtain ⟨a,ha,rfl⟩ := h
      exact hv _ ha
    | zero => exact HasRegularValue.const 0
    | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
    | smul c _ _ h' => exact (HasRegularValue.const c).mul h'
  exact hc (r f) (by rw [hall]; exact Submodule.mem_top)

/-- On a compact realization all coefficients can be tested at the identity.

Blueprint: harish_chandra.regular_evaluation
-/
theorem regular_of_evaluation [Group K] {G : ComplexAffineGroup K}
    {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
    (hG : G.IsReductive) (hr : G.IsRational ρ) (ha : G.FiniteMultiplicities τ)
    (q : W →ₗ[ℂ] E) (hsep : ∀ w, (∀ k, q (τ k w) = 0) → w = 0)
    (A : Ω → ρ.IntertwiningMap τ) (B : ρ.IntertwiningMap τ)
    (h : ∀ v (l : Dual ℂ E), HasRegularValue R S x (fun z ↦ l (q (A z v))) (l (q (B v))))
    (v : V) (f : Dual ℂ W) : HasRegularValue R S x (fun z ↦ f (A z v)) (f (B v)) := by
  obtain ⟨U,hU,hu⟩ := finite_images hG ha hr v
  let t := {g : Dual ℂ W | ∃ k : K, ∃ l : Dual ℂ E, g = l.comp (q.comp (τ k))}
  refine regular_of_separating _ _ ⟨U,hU,fun z ↦ hu (A z)⟩ t ?_ ?_ f
  · intro y hy
    exact hsep y fun k ↦ (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
      fun l ↦ hy _ ⟨k,l,rfl⟩
  · rintro _ ⟨k,l,rfl⟩
    change HasRegularValue R S x (fun z ↦ l (q (τ k (A z v)))) (l (q (τ k (B v))))
    simpa only [IntertwiningMap.isIntertwining] using h (ρ k v) l

end Langlands.HarishChandra
