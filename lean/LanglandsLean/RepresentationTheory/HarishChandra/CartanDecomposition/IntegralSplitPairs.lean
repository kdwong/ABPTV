import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.IwasawaGrading
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PositivePart

/-! # Paired eigenvectors of the integral split grading -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical

namespace Langlands.HarishChandra.Osborne

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Parabolic

variable {u : Type*} [LieRing u] [LieAlgebra ℂ u] {i : u →ₗ⁅ℂ⁆ g} {H : g}

/-- The positive part is orthogonal to the centralizer of its grading.

Blueprint: harish_chandra.integral_split_pairs
-/
theorem split_orthogonal_radical {A Y : g} (ha : ⁅H,A⁆ = 0) (hy : Y ∈ positivePart H) :
    killingForm ℂ g A Y = 0 := by
  induction hy using Submodule.span_induction with
  | mem X hx =>
    obtain ⟨r,hr,he⟩ := hx
    have hh : killingForm ℂ g A ⁅H,X⁆ = 0 := by
      rw [killingForm,← LieModule.traceForm_apply_lie_apply,← lie_skew,ha,neg_zero,map_zero,
        LinearMap.zero_apply]
    rw [he,map_smul,smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (Complex.ofReal_ne_zero.mpr hr.ne')
  | zero => rw [map_zero]
  | add X Y _ _ hx hy => rw [map_add,hx,hy,add_zero]
  | smul c X _ hx => rw [map_smul,hx,smul_zero]

set_option maxHeartbeats 1250000 in
/-- Choose finitely many positive weight vectors and pair them by the involution.

Blueprint: harish_chandra.integral_split_pairs
-/
theorem integral_split_pairs (θ : g ≃ₗ⁅ℂ⁆ g) (hθ : Function.Involutive θ)
    (hf : ∀ x, θ x = x ↔ ∃ U, P.embedding U = x) (ht : θ H = -H)
    (hi : LinearMap.range i.toLinearMap = positivePart H)
    (hn : ∀ X : g, X ≠ 0 → ∀ r : ℝ, 0 < r → ⁅H,X⁆ = (r : ℂ) • X →
      ∃ n : ℕ, 0 < n ∧ (r : ℂ) = (n : ℂ)) :
    ∃ B : Finset g, Submodule.span ℂ (Set.range i) = Submodule.span ℂ (B : Set g) ∧
      ∀ X ∈ B, ∃ (Y : g) (Z : P.group.Lie) (n : ℕ), 0 < n ∧ X + Y = P.embedding Z ∧
        ⁅H,X⁆ = (n : ℂ) • X ∧ ⁅Y,H⁆ = (n : ℂ) • Y := by
  have := P.finite
  let U := {X : g | ∃ r : ℝ, 0 < r ∧ ⁅H,X⁆ = (r : ℂ) • X}
  obtain ⟨B,hB,_,he,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℂ U
  refine ⟨B,?_,fun X hx ↦ ?_⟩
  · change Submodule.span ℂ (LinearMap.range i.toLinearMap : Set g) = _
    rw [Submodule.span_eq,hi,he]
    rfl
  obtain ⟨Z,hZ⟩ := (hf (X + θ X)).mp (by rw [map_add,hθ,add_comm])
  by_cases hz : X = 0
  · exact ⟨θ X,Z,1,one_pos,hZ.symm,by rw [hz,lie_zero,smul_zero],
      by rw [hz,map_zero,zero_lie,smul_zero]⟩
  obtain ⟨r,hr,h⟩ := hB hx
  obtain ⟨n,hp,h'⟩ := hn X hz r hr h
  rw [h'] at h
  refine ⟨θ X,Z,n,hp,hZ.symm,h,?_⟩
  have he' := congrArg θ h
  rw [θ.map_lie,ht,neg_lie,map_smul,lie_skew] at he'
  exact he'

end Langlands.HarishChandra.Osborne
