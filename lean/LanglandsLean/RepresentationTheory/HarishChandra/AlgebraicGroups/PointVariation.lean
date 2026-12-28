import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.LinearCoordinates
import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.SeparableVariation

/-! # The trace variation at points of the affine closure -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Orbit

variable {K V B : Type*} [AddCommGroup V] [Module ℂ V]
  (R : V →ₗ[ℂ] K → ℂ) (u : coordinateRing R →ₐ[ℂ] ℂ)
  [Ring B] [Algebra ℂ B] [Module.Finite ℂ B]

/-- A separable polynomial identity on the orbit survives at each point
of the closure. The first variation against commuting forms is zero.

Blueprint: harish_chandra.coordinate_tangent
-/
theorem point_variation (T : K → B) (b : B)
    (hd : ∀ l : Dual ℂ B, ∃ X, ∀ k, l (T k - b) = centered R u X k)
    (p : Polynomial ℂ) (hp : p.Separable) (hT : ∀ k, aeval (T k) p = 0)
    (f : Dual ℂ B) (hf : ∀ x, f (x * b) = f (b * x)) :
    (fun k ↦ f (T k - b)) ∈ second (centered R u) := by
  refine separable_variation T b hd p hp ?_ hT f hf
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  obtain ⟨g,hg,he⟩ := first_at_point R u ((polynomial_variation T b hd p).1 l)
  have hc : g = algebraMap ℂ (coordinateRing R) (-l (aeval b p)) := by
    refine Subtype.ext (funext fun k ↦ ?_)
    exact (congrFun he k).trans (by simp only [hT,zero_sub,map_neg]; rfl)
  change u g = 0 at hg
  rw [hc,u.commutes,Algebra.algebraMap_self_apply,neg_eq_zero] at hg
  exact hg

end Langlands.HarishChandra.Orbit
