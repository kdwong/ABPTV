import LanglandsLean.RepresentationTheory.HarishChandra.Families.RationalLinearSystem
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # A coefficient determining a morphism on projected spaces -/

noncomputable section

open Module

namespace Langlands.HarishChandra

variable {Ω D U : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]

private def coeff (f : Dual ℂ U) (x : U) : Dual ℂ (End ℂ U) where
  toFun T := f (T x)
  map_add' _ _ := map_add f _ _
  map_smul' _ _ := map_smul f _ _

set_option maxHeartbeats 600000 in
/-- A coefficient separating the solutions at the given point
determines rational ratios regular there.

Blueprint: harish_chandra.projected_equations
-/
theorem projected_equations (R : Subalgebra ℂ (Ω → ℂ)) (S : Set Ω) (z₀ : Ω)
    (A B : Ω → D → End ℂ U)
    (hA : ∀ d x (f : Dual ℂ U), (fun z ↦ f (A z d x)) ∈ R)
    (hB : ∀ d x (f : Dual ℂ U), (fun z ↦ f (B z d x)) ∈ R)
    (u : U) (f : Dual ℂ U)
    (hc : ∀ X : End ℂ U, (∀ d w, X (A z₀ d w) = B z₀ d (X w)) → f (X u) = 0 → X = 0)
    (T : Ω → End ℂ U) (ht : ∀ z ∈ S, ∀ d x, T z (A z d x) = B z d (T z x))
    (v : U) (g : Dual ℂ U) :
    ∃ p ∈ R, ∃ q ∈ R, p z₀ ≠ 0 ∧ ∀ z ∈ S, p z * g (T z v) = q z * f (T z u) := by
  let I := Option (D × U × Dual ℂ U)
  let l : I → Ω → Dual ℂ (End ℂ U) := fun i z ↦
    match i with
    | none => coeff f u
    | some (d,x,a) => coeff a (A z d x) - coeff (a.comp (B z d)) x
  let b : I → Ω → ℂ := fun i ↦ match i with
    | none => 1
    | some _ => 0
  have hl : ∀ i X, (fun z ↦ l i z X) ∈ R := by
    rintro (_ | ⟨d,x,a⟩) X
    · exact R.algebraMap_mem (f (X u))
    · exact R.sub_mem (hA d x (a.comp X)) (hB d (X x) a)
  have h₀ (X : End ℂ U) (hX : ∀ i, l i z₀ X = 0) : X = 0 := by
    have hm (d : D) (x : U) : X (A z₀ d x) = B z₀ d (X x) := by
      refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun a ↦ ?_)
      have eq : a (X (A z₀ d x)) - a (B z₀ d (X x)) = 0 := hX (some (d,x,a))
      rwa [map_sub]
    exact hc X hm (hX none)
  have hb : ∀ i, b i ∈ R := by rintro (_ | _); exact R.one_mem; exact R.zero_mem
  refine rational_linear_system R S z₀ l hl h₀ b hb (fun z ↦ f (T z u)) T ?_
    (fun _ ↦ coeff g v) (fun X ↦ R.algebraMap_mem (g (X v)))
  rintro z hz (_ | ⟨d,x,a⟩)
  · exact (one_mul _).symm
  · change a (T z (A z d x)) - a (B z d (T z x)) = 0 * _
    rw [ht z hz, sub_self, zero_mul]

end Langlands.HarishChandra
