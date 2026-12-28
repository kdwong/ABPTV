import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.FormalHom
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.ShiftIndependent

/-! # Infinitesimal equivariance at an ordinary complex parameter -/

noncomputable section

open Langlands.RealCoveringGroups Module Representation

namespace Langlands.HarishChandra.Formal

variable {K V W : Type*} [Group K] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {τ : Representation ℂ K W} {G : ComplexAffineGroup K}
  {g : Type*} [LieRing g] [LieAlgebra ℂ g]

attribute [local instance 100] LieRing.ofAssociativeRing

variable {σ : ℂ → g →ₗ⁅ℂ⁆ End ℂ V} {δ : ℂ → g →ₗ⁅ℂ⁆ End ℂ W}
  {F : ℕ → IntertwiningMap ρ τ}

set_option maxHeartbeats 950000 in
/-- Compatibility of shift and specialization on scalar coefficients
yields the ordinary intertwining equations.

Blueprint: harish_chandra.formal_equation
-/
theorem specialized_equation (h : IsFormalHom σ δ F) (z : ℂ)
    (hσ : ∀ X v, σ z X v = σ 0 X v + z • (σ 1 X - σ 0 X) v)
    (hδ : ∀ X w, δ z X w = δ 0 X w + z • (δ 1 X - δ 0 X) w)
    (φ : Dual ℂ (ℕ → ℂ))
    (hs : ∀ v (f : Dual ℂ W), φ (fun n ↦ f (F n v)) = z * φ (shift (fun n ↦ f (F n v))))
    (T : IntertwiningMap ρ τ)
    (ht : ∀ v (f : Dual ℂ W), f (T v) = φ (fun n ↦ f (F n v))) (X : g) (v : V) :
    T (σ z X v) = δ z X (T v) := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro f
  let c := fun n ↦ f (F n (σ 0 X v) - δ 0 X (F n v))
  have hc : φ c = z * φ (shift c) := by
    let u := fun n ↦ f (F n (σ 0 X v))
    let w := fun n ↦ (f.comp (δ 0 X)) (F n v)
    have he : c = u-w := funext fun _ ↦ map_sub f _ _
    rw [he,map_sub,map_sub shift,map_sub φ,mul_sub]
    exact congrArg₂ (· - ·) (hs _ f) (hs v (f.comp (δ 0 X)))
  let m := fun n ↦ f (F n ((σ 1 X - σ 0 X) v) - (δ 1 X - δ 0 X) (F n v))
  have hm : m = -shift c := by
    funext n
    cases n with
    | zero =>
      change f (_ - _) = -(0 : ℂ)
      rw [h.leading,map_zero,neg_zero]
    | succ n =>
      change f (_ - _) = -f (_ - _)
      rw [eq_neg_of_add_eq_zero_left (h.coefficients n X v),map_neg]
  have eq (A : End ℂ V) (B : End ℂ W) :
      f (T (A v) - B (T v)) = φ (fun n ↦ f (F n (A v) - B (F n v))) := by
    rw [map_sub,ht,← LinearMap.comp_apply f B,ht,← map_sub]
    exact congrArg φ (funext fun _ ↦ (map_sub f _ _).symm)
  rw [hσ,hδ,map_add,map_smul,add_sub_add_comm,← smul_sub,map_add,map_smul,smul_eq_mul,eq,eq]
  change φ c + z * φ m = 0
  rw [hm,map_neg,mul_neg,← hc,add_neg_cancel]

end Langlands.HarishChandra.Formal
