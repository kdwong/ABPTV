import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.CompactRealForm
import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.CompactDifferential
import Mathlib.Analysis.RCLike.Extend

/-! # Restricting real linear coordinates to the compact group -/

noncomputable section

open Module Langlands.RealCoveringGroups MeasureTheory

namespace Langlands.HarishChandra.Jacquet

variable {K J V : Type*} [Group K] [Fintype J] {G : ComplexAffineGroup K}
  {Z : J → G.Lie} (M : CompactRealForm G Z)
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  {ρ : Representation ℂ K V} (h : G.IsRational ρ)

include h

/-- Every real matrix coefficient is continuous on the compact real form.

Blueprint: harish_chandra.dual_real_path
-/
theorem CompactRealForm.coefficient_real (v : V) (x : Dual ℝ V) :
    Continuous (fun k : M.L ↦ x (ρ (M.a k) v)) := by
  obtain ⟨a,ha,_⟩ := compactDifferential_spec h 0 v (x.extendRCLike (𝕜 := ℂ))
  have he : (fun k : M.L ↦ x (ρ (M.a k) v)) =
      fun k ↦ (G.point (M.a k) a).re := by
    funext k
    rw [ha]
    exact (Dual.re_extendRCLike_apply (𝕜 := ℂ) x _).symm
  rw [he]
  exact Complex.continuous_re.comp (M.continuous a)

/-- A common tangent curve for all real matrix coefficients.

Blueprint: harish_chandra.dual_real_path
-/
theorem CompactRealForm.tangent_real (i : J) :
    ∃ γ : ℝ → M.L, γ 0 = 1 ∧ ∀ (v : V) (x : Dual ℝ V),
      HasDerivAt (fun t ↦ x (ρ (M.a (γ t)) v)) (x (compactDifferential h (Z i) v)) 0 := by
  obtain ⟨γ,hγ,hd⟩ := M.paths.tangent 1 i
  refine ⟨γ,hγ,fun v x ↦ ?_⟩
  obtain ⟨a,ha,he⟩ := compactDifferential_spec h (Z i) v (x.extendRCLike (𝕜 := ℂ))
  have hf := hd a
  change HasDerivAt (fun t ↦ G.point (M.a (γ t)) a)
    (G.point (M.a 1) ((Z i).val a)) 0 at hf
  rw [map_one,G.point_one] at hf
  change HasDerivAt _ (G.tangent (Z i) a) _ at hf
  rw [he] at hf
  simp only [ha] at hf
  have hr : HasDerivAt (fun t ↦ RCLike.re (x.extendRCLike (ρ (M.a (γ t)) v) : ℂ))
      (RCLike.re (x.extendRCLike (compactDifferential h (Z i) v) : ℂ)) 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hf
  simpa only [Dual.re_extendRCLike_apply] using hr

end Langlands.HarishChandra.Jacquet
