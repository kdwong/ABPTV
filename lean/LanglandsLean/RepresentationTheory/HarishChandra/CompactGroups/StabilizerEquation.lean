import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.CompactRealForm
import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.InverseCoefficient

/-! # A nonnegative regular function separating a point from a stabilizer -/

noncomputable section

open MeasureTheory Set Module Langlands.RealCoveringGroups
open scoped ComplexConjugate

namespace Langlands.HarishChandra.Jacquet.CompactRealForm

variable {K J : Type*} [Group K] [Fintype J] {G : ComplexAffineGroup K}
  {Z : J → G.Lie} (M : CompactRealForm G Z)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}

set_option maxHeartbeats 1600000 in
/-- The square of a compact coefficient is regular and left invariant under a
possibly complex stabilizing element.

Blueprint: harish_chandra.stabilizer_equation
-/
theorem stabilizer_equation (h : G.IsRational ρ) (v : V) {σ : V →ₗ⋆[ℂ] V}
    (hs : ∀ u, σ (ρ (M.a u)⁻¹ v) = ρ (M.a u)⁻¹ v)
    (z : K) (hz : ρ z v = v) (k : M.L) (hk : ρ (M.a k) v ≠ v) :
    ∃ p : G.Coord, (∀ x, G.point (z*x) p = G.point x p) ∧ G.point 1 p = 0 ∧
      (∀ y, (G.point (M.a y) p).im = 0 ∧ 0 ≤ (G.point (M.a y) p).re) ∧
      0 < (G.point (M.a k) p).re := by
  have h₀ : σ v = v := by simpa using hs 1
  have h₁ : ρ z⁻¹ v = v := by
    calc
      ρ z⁻¹ v = ρ z⁻¹ (ρ z v) := by rw [hz]
      _ = v := by rw [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply]
  have h₂ : ρ (M.a k)⁻¹ v - v ≠ 0 := by
    intro hh
    apply hk
    calc
      ρ (M.a k) v = ρ (M.a k) (ρ (M.a k)⁻¹ v) := by rw [sub_eq_zero.mp hh]
      _ = v := by rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply]
  rw [ne_eq,← forall_dual_apply_eq_zero_iff ℂ] at h₂
  obtain ⟨q,hq⟩ := not_forall.mp h₂
  let q' : Dual ℂ V :=
    { toFun := fun X ↦ conj (q (σ X))
      map_add' := fun x y ↦ by rw [map_add,map_add,map_add]
      map_smul' := fun c v ↦ by
        rw [map_smulₛₗ,map_smul,smul_eq_mul,map_mul,starRingEnd_self_apply]
        rfl }
  let b (l : Dual ℂ V) := inverseCoefficient h l v - algebraMap ℂ G.Coord (l v)
  have he (l x) : G.point x (b l) = l (ρ x⁻¹ v - v) := by
    rw [map_sub]
    simp only [map_sub,inverseCoefficient_point,AlgHom.commutes,Algebra.algebraMap_self_apply]
  have hi (l x) : G.point (z*x) (b l) = G.point x (b l) := by
    rw [he,he,mul_inv_rev,map_mul,End.mul_apply,h₁]
  have hp (u) : G.point (M.a u) (b q * b q') =
      (Complex.normSq (q (ρ (M.a u)⁻¹ v - v)) : ℂ) := by
    rw [map_mul,he,he,← Complex.mul_conj]
    change _ * conj (q (σ (_ - _))) = _
    rw [map_sub σ,hs,h₀]
  refine ⟨b q * b q',fun x ↦ by rw [map_mul (G.point (z*x)),map_mul (G.point x),hi,hi],?_,fun y ↦ ?_,?_⟩
  · rw [map_mul,he,inv_one,map_one,End.one_apply,sub_self,map_zero,zero_mul]
  · rw [hp,Complex.ofReal_im,Complex.ofReal_re]
    exact ⟨rfl,Complex.normSq_nonneg _⟩
  · rw [hp,Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hq

end Langlands.HarishChandra.Jacquet.CompactRealForm
