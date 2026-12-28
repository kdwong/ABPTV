import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.DualSquares
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactSquares
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.DFinsupp

/-! # Expansion of real forms in compact Casimir eigenforms -/

noncomputable section

open RealInnerProductSpace Module.End

namespace Langlands.HarishChandra.Casimir

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
  {Z : ι → Module.End ℝ V}

set_option backward.isDefEq.respectTransparency false in
/-- The finite expansion uses only the compact action on the dual.

Blueprint: harish_chandra.finite_spectral_forms
-/
theorem spectral_forms
    (B : InnerProductSpace.Core ℝ (Module.Dual ℝ V))
    (hB : ∀ i x y, B.inner x ((Z i).dualMap y) = -B.inner ((Z i).dualMap x) y) (q : Module.Dual ℝ V) :
    ∃ (s : Finset ℝ) (f : ℝ → Module.Dual ℝ V),
      q = ∑ r ∈ s, f r ∧ (∀ r ∈ s, 0 ≤ r) ∧
      (∀ r ∈ s, ∃ v, v ≠ 0 ∧ laplacian Z v = r • v) ∧
      ∀ r ∈ s, ∀ v, f r (laplacian Z v) = r * f r v := by
  classical
  let : InnerProductSpace.Core ℝ (Module.Dual ℝ V) := B
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := Module.Dual ℝ V)
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ (Module.Dual ℝ V))
  let T : ι → Module.End ℝ (Module.Dual ℝ V) := fun i ↦ (Z i).dualMap
  have hs : ∀ i x y, ⟪x, T i y⟫ = -⟪T i x, y⟫ := hB
  have ht : (⨆ r : ℝ, (laplacian T).eigenspace r) = ⊤ :=
    Submodule.orthogonal_eq_bot_iff.mp
      (laplacian_symmetric hs).orthogonalComplement_iSup_eigenspaces_eq_bot
  have hm : q ∈ ⨆ r : ℝ, (laplacian T).eigenspace r := ht.symm ▸ Submodule.mem_top
  obtain ⟨s,hs'⟩ := Submodule.mem_iSup_iff_exists_finset.mp hm
  obtain ⟨g,hg⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hs'
  let f (r : ℝ) := (g r).val
  have hf (r) : laplacian T (f r) = r • f r := mem_eigenspace_iff.mp (g r).property
  refine ⟨s.filter (fun r ↦ f r ≠ 0), f, ?_, ?_, ?_, ?_⟩
  · exact hg.symm.trans (Finset.sum_subset (Finset.filter_subset _ _) fun r hr hn ↦
      Classical.byContradiction fun h ↦ hn (Finset.mem_filter.mpr ⟨hr,h⟩)).symm
  · intro r hr
    have hr₀ := (Finset.mem_filter.mp hr).2
    have h := inner_laplacian hs (f r) (f r)
    rw [hf, real_inner_smul_right] at h
    simp only [real_inner_self_eq_norm_sq] at h
    have hp : 0 < ‖f r‖ ^ 2 := pow_pos (norm_pos_iff.mpr hr₀) _
    exact nonneg_of_mul_nonneg_left (h.symm ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hp
  · intro r hr
    exact eigenvalue_of_dual (Z := Z) (hasEigenvalue_of_hasEigenvector
      (show (laplacian T).HasEigenvector r (f r) from
        ⟨(g r).property,(Finset.mem_filter.mp hr).2⟩))
  intro r _ v
  exact (dual_laplacian Z (f r) v).symm.trans (LinearMap.congr_fun (hf r) v)

end Langlands.HarishChandra.Casimir
