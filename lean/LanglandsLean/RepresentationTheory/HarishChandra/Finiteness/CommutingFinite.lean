import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FiniteGrading
import Mathlib.LinearAlgebra.Charpoly.Basic

/-! # Commuting operators with finite dimensional polynomial kernels -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {A B : End ℂ V}

/-- A commuting operator acts locally finitely on the locally finite part
when all polynomial kernels for the first operator are finite dimensional.

Blueprint: harish_chandra.commuting_finite
-/
theorem finiteFor_le_of_commute (hc : ∀ v, A (B v) = B (A v))
    (hA : ∀ p : Polynomial ℂ, p ≠ 0 → Module.Finite ℂ (LinearMap.ker (aeval A p))) :
    finiteFor A ≤ finiteFor B := by
  rintro v ⟨p,hp,hv⟩
  let U := LinearMap.ker (aeval A p)
  have : Module.Finite ℂ U := hA p hp
  have hs (x) (hx : x ∈ U) : B x ∈ U := by
    change aeval A p (B x) = 0
    rw [← polynomial_intertwine (T := B) (A := A) (B := A) (fun v ↦ (hc v).symm),
      LinearMap.mem_ker.mp hx,map_zero]
  let C : End ℂ U := B.restrict hs
  have he (x : U) : U.subtype (C x) = B (U.subtype x) := rfl
  refine ⟨C.charpoly,C.charpoly_monic.ne_zero,?_⟩
  have he' := polynomial_intertwine he C.charpoly (⟨v,hv⟩ : U)
  rw [C.aeval_self_charpoly,LinearMap.zero_apply,map_zero] at he'
  exact he'.symm

/-- Independence of the locally finite part under a change of grading.

Blueprint: harish_chandra.commuting_finite
-/
theorem finiteFor_eq_of_commute (hc : ∀ v, A (B v) = B (A v))
    (hA : ∀ p : Polynomial ℂ, p ≠ 0 → Module.Finite ℂ (LinearMap.ker (aeval A p)))
    (hB : ∀ p : Polynomial ℂ, p ≠ 0 → Module.Finite ℂ (LinearMap.ker (aeval B p))) :
    finiteFor A = finiteFor B :=
  le_antisymm (finiteFor_le_of_commute hc hA)
    (finiteFor_le_of_commute (fun v ↦ (hc v).symm) hB)

end Langlands.HarishChandra.Jacquet
