import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicSplitting
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ThreeSigns

/-! # Positive real weights of an inner derivation -/

noncomputable section

open Module LieAlgebra

namespace Langlands.HarishChandra.Parabolic

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

/-- The sum of the positive real eigenspaces of the inner derivation.

Blueprint: harish_chandra.positive_part
-/
def positivePart (a : g) : Submodule ℂ g :=
  Submodule.span ℂ {X : g | ∃ c : ℝ, 0 < c ∧ ⁅a,X⁆ = (c : ℂ) • X}

variable {a X Y : g}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Lie homomorphisms transport the positive summand.

Blueprint: harish_chandra.positive_brackets
-/
theorem positivePart_map {g' : Type*} [LieRing g'] [LieAlgebra ℂ g'] (φ : g →ₗ⁅ℂ⁆ g') (hx : X ∈ positivePart a) :
    φ X ∈ positivePart (φ a) := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨r,hr,he⟩ := hv
    exact Submodule.subset_span ⟨r,hr,by rw [← φ.map_lie,he,map_smul]⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul c x _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

/-- The positive summand is an ideal in its sum with the centralizer.

Blueprint: harish_chandra.positive_brackets
-/
theorem positivePart_lie (hx : ⁅a,X⁆ = 0 ∨ X ∈ positivePart a)
    (hy : Y ∈ positivePart a) : ⁅X,Y⁆ ∈ positivePart a := by
  have h (v : g) (r : ℝ) (hr : 0 ≤ r) (he : ⁅a,v⁆ = (r : ℂ) • v) :
      ⁅v,Y⁆ ∈ positivePart a := by
    induction hy using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨s,hs,hf⟩ := hw
      exact Submodule.subset_span ⟨r+s,add_pos_of_nonneg_of_pos hr hs,by
        rw [leibniz_lie,he,hf,smul_lie,lie_smul,Complex.ofReal_add,add_smul]⟩
    | zero => rw [lie_zero]; exact Submodule.zero_mem _
    | add x y _ _ h k => rw [lie_add]; exact Submodule.add_mem _ h k
    | smul c x _ h => rw [lie_smul]; exact Submodule.smul_mem _ _ h
  rcases hx with hx|hx
  · exact h X 0 le_rfl (by rw [hx,Complex.ofReal_zero,zero_smul])
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨r,hr,he⟩ := hv
    exact h v r hr.le he
  | zero => rw [zero_lie]; exact Submodule.zero_mem _
  | add x y _ _ h k => rw [add_lie]; exact Submodule.add_mem _ h k
  | smul c x _ h => rw [smul_lie]; exact Submodule.smul_mem _ _ h

/-- Independence from the nonpositive summands.

Blueprint: harish_chandra.positive_brackets
-/
theorem positivePart_disjoint (hx : X ∈ positivePart a) (hy : ⁅a,Y⁆ = 0)
    (h : X - Y ∈ positivePart (-a)) : X = 0 := by
  let D := ad ℂ g a
  let S := {z : ℂ | 0 < z.re}
  let U := ⨆ z ∈ S, D.eigenspace z
  let V := ⨆ z ∈ Sᶜ, D.eigenspace z
  have hu : positivePart a ≤ U := by
    refine Submodule.span_le.mpr ?_
    rintro v ⟨r,hr,he⟩
    exact Submodule.mem_iSup_of_mem (r : ℂ)
      (Submodule.mem_iSup_of_mem (show (r : ℂ) ∈ S from hr) (End.mem_eigenspace_iff.mpr he))
  have hv : positivePart (-a) ≤ V := by
    refine Submodule.span_le.mpr ?_
    rintro v ⟨r,hr,he⟩
    rw [neg_lie,neg_eq_iff_eq_neg,← neg_smul] at he
    exact Submodule.mem_iSup_of_mem (-(r : ℂ)) (Submodule.mem_iSup_of_mem
      (show -(r : ℂ) ∈ Sᶜ from not_lt.mpr (neg_nonpos.mpr hr.le)) (End.mem_eigenspace_iff.mpr he))
  have hy' : Y ∈ V := Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem
    (show (0 : ℂ) ∈ Sᶜ by simp [S]) (End.mem_eigenspace_iff.mpr (hy.trans (zero_smul ℂ Y).symm)))
  have hd : Disjoint U V := D.eigenspaces_iSupIndep.disjoint_biSup_biSup disjoint_compl_right
  exact (Submodule.disjoint_def.mp hd) X (hu hx) ((V.sub_mem_iff_left hy').mp (hv h))

end Langlands.HarishChandra.Parabolic
