import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.OrbitalDifferential
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # Orbits with an open stabilizer -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Orbit

variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]

/-- Translates indexed by distinct orbit points are separated by
evaluations in a finite-dimensional space.

Blueprint: harish_chandra.finite_open_orbit
-/
theorem finite_orbit_of_locus (G : ComplexAffineGroup K)
    (ρ : Representation ℂ K V) (v : V) (t : G.Coord)
    (ht : G.point 1 t = 1) (hs : ∀ k, G.point k t ≠ 0 → ρ k v = v) :
    (Set.range fun k ↦ ρ k v).Finite := by
  classical
  let U := Set.range fun k ↦ ρ k v
  choose k hk using fun x : U ↦ x.property
  change ∀ x : U, ρ (k x) v = x.val at hk
  let f := fun x ↦ G.point x t
  have hf : G.Regular f := ⟨t,fun _ ↦ rfl⟩
  obtain ⟨W,hW,hw⟩ := (regularFunctions.translate (scalar_regular hf)).1
  let F (x : U) : W := ⟨_,hw (k x)⟩
  let l (x : U) : Dual ℂ W := (LinearMap.proj (k x)⁻¹).comp W.subtype
  have hi : LinearIndependent ℂ F := by
    refine LinearIndependent.of_pairwise_dual_eq_zero_one F l ?_ (fun x ↦ ?_)
    · intro x y hxy
      change G.point ((k x)⁻¹ * k y) t = 0
      by_contra hn
      have he := congrArg (ρ (k x)) (hs _ hn)
      rw [← End.mul_apply,← map_mul,mul_inv_cancel_left,hk,hk] at he
      exact hxy (Subtype.ext he.symm)
    change G.point ((k x)⁻¹ * k x) t = 1
    rwa [inv_mul_cancel]
  exact Set.finite_coe_iff.mp hi.finite

end Langlands.HarishChandra.Orbit
