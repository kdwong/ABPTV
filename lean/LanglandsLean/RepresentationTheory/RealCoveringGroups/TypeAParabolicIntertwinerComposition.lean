import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAParabolicCoordinateInterchanges
import Mathlib.Data.Complex.Basic
import Mathlib.RepresentationTheory.Intertwining

/-! # Composition of the interblock intertwiners -/

namespace Langlands.RealCoveringGroups

open Relation Representation

/-- On a common compact realization, a directed sequence of admissible
interchanges preserves the normalized spherical vector and the specified
compact multiplicity bijection under composition of the intertwiners.

Blueprint: unitary_shimura.type_a_parabolic_coordinate_interchanges
-/
theorem typeAParabolicIntertwiner_of_adjacent
    {J K L V W : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (b : J → Bool) (lam : J → ℝ) (ρ : Representation ℂ K V)
    (μ : Representation ℂ K W) (d : List J → L → Module.End ℂ V) (v₀ : V)
    (hstep : ∀ {u v}, typeAParabolicAdjacentInterchange b lam u v →
      ∃ T : ρ.IntertwiningMap ρ,
        (∀ X w, T (d u X w) = d v X (T w)) ∧ T v₀ = v₀ ∧
          Function.Bijective (fun f : μ.IntertwiningMap ρ ↦ T.comp f))
    {u v : List J} (h : ReflTransGen (typeAParabolicAdjacentInterchange b lam) u v) :
    ∃ T : ρ.IntertwiningMap ρ,
      (∀ X w, T (d u X w) = d v X (T w)) ∧ T v₀ = v₀ ∧
        Function.Bijective (fun f : μ.IntertwiningMap ρ ↦ T.comp f) := by
  induction h with
  | refl =>
    refine ⟨IntertwiningMap.id ρ, fun _ _ ↦ rfl, rfl, ?_⟩
    rw [show (fun f : μ.IntertwiningMap ρ ↦ (IntertwiningMap.id ρ).comp f) = id from
      funext fun f ↦ DFunLike.ext _ _ fun _ ↦ rfl]
    exact Function.bijective_id
  | @tail a c _ hadj ih =>
    obtain ⟨T, hT, hTv, hTb⟩ := ih
    obtain ⟨S, hS, hSv, hSb⟩ := hstep hadj
    refine ⟨S.comp T, ?_, ?_, ?_⟩
    · intro X w
      change S (T (d u X w)) = d c X (S (T w))
      rw [hT, hS]
    · change S (T v₀) = v₀
      rw [hTv, hSv]
    · have hcomp (f : μ.IntertwiningMap ρ) :
          (S.comp T).comp f = S.comp (T.comp f) := DFunLike.ext _ _ fun _ ↦ rfl
      simp only [hcomp]
      exact hSb.comp hTb

end Langlands.RealCoveringGroups
