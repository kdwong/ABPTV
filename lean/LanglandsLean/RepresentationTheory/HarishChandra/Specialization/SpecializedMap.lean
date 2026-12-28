import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularVectors

/-! # Linear specialization and equivariance -/

noncomputable section

open Module

namespace Langlands.HarishChandra

variable {Ω V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {R : Subalgebra ℂ (Ω → ℂ)} {S : Set Ω} {x : Ω}
  (hd : ∀ p ∈ R, (∀ z ∈ S, p z = 0) → p x = 0)
  (A : Ω → V →ₗ[ℂ] W)
  (hA : ∀ v, ∃ U : Submodule ℂ W, Module.Finite ℂ U ∧ ∀ z, A z v ∈ U)

private theorem dual_ext {v w : W} (h : ∀ f : Dual ℂ W, f v = f w) : v = w := by
  apply sub_eq_zero.mp
  exact (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun f ↦ by rw [map_sub, h f, sub_self]

include hd hA

/-- Regular values on individual scalar coefficients give a unique
linear specialization if the images of each vector span a finite space.

Blueprint: harish_chandra.specialized_map
-/
theorem specialize_map
    (h : ∀ v (f : Dual ℂ W), ∃ c, HasRegularValue R S x (fun z ↦ f (A z v)) c) :
    ∃! B : V →ₗ[ℂ] W, ∀ v (f : Dual ℂ W), HasRegularValue R S x (fun z ↦ f (A z v)) (f (B v)) := by
  choose b hb using fun v ↦ regular_vector (fun z ↦ A z v) (hA v) (h v)
  have hadd (v w) : b (v+w) = b v + b w := by
    refine dual_ext fun f ↦ ?_
    rw [map_add]
    refine (hb _ f).unique (((hb v f).add (hb w f)).congr ?_) hd
    intro z hz
    rw [map_add, map_add]
  have hsmul (c : ℂ) (v : V) : b (c • v) = c • b v := by
    refine dual_ext fun f ↦ ?_
    rw [map_smul, smul_eq_mul]
    refine (hb _ f).unique (((HasRegularValue.const c).mul (hb v f)).congr ?_) hd
    intro z hz
    rw [map_smul, map_smul, smul_eq_mul]
  let B : V →ₗ[ℂ] W := ⟨⟨b, hadd⟩, hsmul⟩
  exact ⟨B, hb, fun B' hB ↦ LinearMap.ext fun v ↦ dual_ext fun f ↦ (hB v f).unique (hb v f) hd⟩

/-- Specialization of an intertwining relation with polynomial actions.

Blueprint: harish_chandra.specialized_map
-/
theorem specialize_relation {B : V →ₗ[ℂ] W}
    (hB : ∀ v (f : Dual ℂ W), HasRegularValue R S x (fun z ↦ f (A z v)) (f (B v)))
    (P : Ω → End ℂ V) (Q : Ω → End ℂ W)
    (hu : ∀ v, ∃ U : Submodule ℂ V, Module.Finite ℂ U ∧ ∀ z, P z v ∈ U)
    (hp : ∀ v (f : Dual ℂ V), (fun z ↦ f (P z v)) ∈ R)
    (hq : ∀ w (f : Dual ℂ W), (fun z ↦ f (Q z w)) ∈ R)
    (he : ∀ z ∈ S, ∀ v, A z (P z v) = Q z (A z v)) (v : V) :
    B (P x v) = Q x (B v) := by
  refine dual_ext fun f ↦ ?_
  have ha := regular_pairing (fun z ↦ P z v) (fun z ↦ f.comp (A z)) (P x v) (f.comp B)
    (hu v) (fun l ↦ HasRegularValue.of_mem (hp v l)) (fun w ↦ hB w f)
  have hb := regular_pairing (fun z ↦ A z v) (fun z ↦ f.comp (Q z)) (B v) (f.comp (Q x))
    (hA v) (hB v) (fun w ↦ HasRegularValue.of_mem (hq w f))
  exact ha.unique (hb.congr (fun z hz ↦ congrArg f (he z hz v).symm)) hd

end Langlands.HarishChandra
