import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.RealFrameAction
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactFormRestriction
import Mathlib.Analysis.RCLike.Extend

/-! # Orthogonality on the full algebraic compact group -/

noncomputable section

open Langlands.RealCoveringGroups Module
open scoped Classical InnerProductSpace ComplexConjugate

namespace Langlands.HarishChandra.Jacquet

variable {K J : Type*} [Group K] [Fintype J] {G : ComplexAffineGroup K}
  {Z : J → G.Lie} (M : CompactRealForm G Z)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A real coefficient restricts from a regular complex function.

Blueprint: harish_chandra.regular_frame_action
-/
theorem CompactRealForm.regular_real_coefficient
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    {ρ : Representation ℂ K V} (h : G.IsRational ρ) (v : V) (x : Dual ℝ V) :
    ∃ f : G.Coord, ∀ k, G.point (M.a k) f = (x (ρ (M.a k) v) : ℂ) := by
  obtain ⟨f,hf⟩ := h.2 v (x.extendRCLike (𝕜 := ℂ))
  obtain ⟨g,hg⟩ := M.conjugate_points f
  refine ⟨algebraMap ℂ G.Coord (2⁻¹ : ℂ) * (f + g),fun k ↦ ?_⟩
  rw [map_mul,map_add,(G.point _).commutes,hg,hf,Complex.add_conj]
  rw [Algebra.algebraMap_self_apply,Complex.ofReal_mul,Complex.ofReal_ofNat,← mul_assoc,inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),one_mul]
  exact congrArg Complex.ofReal (Dual.re_extendRCLike_apply (𝕜 := ℂ) x _)

set_option maxHeartbeats 1550000 in
/-- Extend the orthogonal matrix equations and expansions by density.

Blueprint: harish_chandra.regular_frame_action
-/
theorem CompactRealForm.orthogonal_directions
    {V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Module ℂ V]
    [IsScalarTower ℝ ℂ V] [Fintype I] {ρ : Representation ℂ K V} (h : G.IsRational ρ)
    (U : Submodule ℝ V) (z : I → V)
    (hz : ∀ i, z i ∈ U)
    (ho : ∀ i, z i ≠ 0 → ∀ j, ⟪z i,z j⟫_ℝ = if i = j then 1 else 0)
    (he : ∀ v ∈ U, ∑ i, ⟪z i,v⟫_ℝ • z i = v)
    (ht : ∀ k, ∀ v ∈ U, ρ (M.a k) v ∈ U)
    (hi : ∀ k, ∀ x ∈ U, ∀ y ∈ U, ⟪ρ (M.a k) x,ρ (M.a k) y⟫_ℝ = ⟪x,y⟫_ℝ)
    (k : K) :
    ∃ c : I → I → ℂ, (∀ j l, (∑ i, c i j * c i l) = if j = l then 1 else 0) ∧
      ∀ i, ρ k (z i) = ∑ j, c i j • z j := by
  let f (i j : I) (a : M.L) :=
    if z j = 0 then (if i = j then (1:ℝ) else 0) else ⟪z j,ρ (M.a a) (z i)⟫_ℝ
  have hf (a : M.L) :
      (∀ j l, ∑ i, f i j a * f i l a = if j = l then 1 else 0) ∧
      ∀ i, ρ (M.a a) (z i) = ∑ j, f i j a • z j := by
    refine Casimir.real_frame_action U z hz ho he _ (map_zero _) (ht a)
      (fun v hv ↦ ⟨_,ht a⁻¹ v hv,?_⟩) (hi a)
    rw [← End.mul_apply,← map_mul,← map_mul,mul_inv_cancel,map_one,map_one,End.one_apply]
  have hc (i j : I) : ∃ u : G.Coord, ∀ a, G.point (M.a a) u = (f i j a : ℂ) := by
    by_cases hj : z j = 0
    · refine ⟨algebraMap ℂ G.Coord (if i = j then (1:ℂ) else 0),fun a ↦ ?_⟩
      simp [f,hj,apply_ite Complex.ofReal]
    simp only [f,if_neg hj]
    exact M.regular_real_coefficient h (z i) (innerₗ V (z j))
  choose u hu using hc
  refine ⟨fun i j ↦ G.point k (u i j),fun j l ↦ ?_,fun i ↦ ?_⟩
  · have he : (∑ i, u i j * u i l) = (if j = l then 1 else 0) := by
      refine M.dense_points fun a ↦ ?_
      simp only [map_sum,map_mul,hu,apply_ite (G.point _),map_one,map_zero]
      simpa only [Complex.ofReal_sum,Complex.ofReal_mul,apply_ite Complex.ofReal,
        Complex.ofReal_one,Complex.ofReal_zero] using congrArg Complex.ofReal ((hf a).1 j l)
    simpa only [map_sum,map_mul,apply_ite (G.point k),map_one,map_zero] using
      congrArg (G.point k) he
  · refine M.dense_points.ext_vector (f := fun k ↦ ρ k (z i))
      (g := fun k ↦ ∑ j, G.point k (u i j) • z j) (h.2 (z i)) ?_ ?_ k
    · intro l
      refine ⟨∑ j, u i j * algebraMap ℂ G.Coord (l (z j)),fun a ↦ ?_⟩
      simp only [map_sum,map_smul,map_mul,(G.point a).commutes,Algebra.algebraMap_self_apply,smul_eq_mul]
    intro a
    refine ((hf a).2 i).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [hu]
    exact (IsScalarTower.algebraMap_smul ℂ (f i j a) (z j)).symm

end Langlands.HarishChandra.Jacquet
