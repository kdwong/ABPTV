import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.TangentFunctions
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactFormRestriction
import Mathlib.Analysis.Complex.Basic

/-! # Real tangent vectors and the action of the compact real form -/

noncomputable section

open Langlands.RealCoveringGroups Module
open scoped ComplexConjugate

namespace Langlands.HarishChandra.Jacquet

variable {K J : Type*} [Group K] [Fintype J] {G : ComplexAffineGroup K}
  {Z : J → G.Lie} (M : CompactRealForm G Z)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1450000 in
/-- The coefficients of a tangent vector to a real curve may be taken real.

Blueprint: harish_chandra.real_tangent_conjugation
-/
theorem CompactRealForm.real_curve_span {Y : G.Lie} (hy : Y ∈ Submodule.span ℂ (Set.range Z))
    (γ : ℝ → M.L)
    (hd : ∀ f, HasDerivAt (fun t ↦ G.point (M.a (γ t)) f) (G.tangent Y f) 0) :
    Y ∈ Submodule.span ℝ (Set.range Z) := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hy
  have he : (∑ j, conj (c j) • Z j) = Y := by
    refine Orbit.tangent_ext fun f ↦ ?_
    obtain ⟨g,hg⟩ := M.conjugate_points f
    have hd' (X : G.Lie) (δ : ℝ → M.L)
        (h : ∀ a, HasDerivAt (fun t ↦ G.point (M.a (δ t)) a) (G.tangent X a) 0) :
        conj (G.tangent X g) = G.tangent X f := by
      have h' := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (h g)
      have hh : (Complex.conjCLE.toContinuousLinearMap ∘
          (fun t ↦ G.point (M.a (δ t)) g)) = fun t ↦ G.point (M.a (δ t)) f := by
        funext t
        change conj (G.point (M.a (δ t)) g) = _
        rw [hg,starRingEnd_self_apply]
      rw [hh] at h'
      exact h'.unique (h f)
    have hz (j) : conj (G.tangent (Z j) g) = G.tangent (Z j) f := by
      obtain ⟨δ,_,hδ⟩ := M.paths.tangent 1 j
      refine hd' _ δ fun a ↦ ?_
      have h := hδ a
      change HasDerivAt _ (G.point (M.a 1) ((Z j).val a)) 0 at h
      rw [map_one,G.point_one] at h
      exact h
    let l (a : G.Coord) : Dual ℂ G.Lie :=
      { toFun := fun X ↦ G.tangent X a
        map_add' := fun X W ↦ Orbit.tangent_add G X W a
        map_smul' := fun c X ↦ Orbit.tangent_smul G c X a }
    rw [← hd' Y γ hd,← hc]
    change l f _ = conj (l g _)
    simp only [map_sum,map_smul,smul_eq_mul,map_mul]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (conj (c j) * ·) (hz j).symm
  refine (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨fun j ↦ (c j).re,?_⟩
  have h := congrArg (fun x ↦ (2:ℂ)⁻¹ • x) (congrArg₂ (· + ·) hc he)
  rw [← two_smul ℂ Y,inv_smul_smul₀ two_ne_zero,← Finset.sum_add_distrib,Finset.smul_sum] at h
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h
  rw [← add_smul,smul_smul,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat,
    inv_mul_cancel_left₀ two_ne_zero,Complex.coe_smul]

/-- Conjugating the compact tangent curves preserves the real span of their velocities.

Blueprint: harish_chandra.real_tangent_conjugation
-/
theorem CompactRealForm.real_conjugate_span {Y : G.Lie}
    (hy : Y ∈ Submodule.span ℂ (Set.range Z)) (k : M.L) (j : J)
    (h : G.IsConjugateTangent (M.a k) (Z j) Y) :
    Y ∈ Submodule.span ℝ (Set.range Z) := by
  obtain ⟨γ,_,hγ⟩ := M.paths.tangent 1 j
  refine M.real_curve_span hy (fun t ↦ k * γ t * k⁻¹) fun f ↦ ?_
  obtain ⟨b,hb,he⟩ := h f
  have hh := hγ b
  change HasDerivAt (fun t ↦ G.point (M.a (γ t)) b) (G.point (M.a 1) ((Z j).val b)) 0 at hh
  rw [map_one,G.point_one] at hh
  rw [← he]
  simp only [map_mul,map_inv,hb] at hh ⊢
  exact hh

end Langlands.HarishChandra.Jacquet
