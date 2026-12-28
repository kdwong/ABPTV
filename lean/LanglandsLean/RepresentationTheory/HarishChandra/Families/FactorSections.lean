import LanglandsLean.RepresentationTheory.HarishChandra.Families.AffineFactors
import LanglandsLean.RepresentationTheory.HarishChandra.Families.VectorPolynomial
import Mathlib.Data.Set.Countable

/-! # Polynomial sections from moving factors -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

local notation "PV" => PolynomialModule ℂ V
local notation "ev" => PolynomialModule.eval (R := ℂ) (M := V)
variable {ι : Type*}

/-- Products of affine factors applied to a fixed vector are polynomial in the parameter.

Blueprint: harish_chandra.factor_sections
-/
theorem factor_sections {B : ℂ → End ℂ V} (hB : ∀ z, B z = B 0 + z • (B 1 - B 0))
    (a b : ι → ℂ) (L : List ι) (v : V) :
    ∃ f : PV, ∀ z, ev z f = aeval (B z) (affineFactors a b L z) v := by
  induction L with
  | nil =>
    exact ⟨PolynomialModule.single ℂ 0 v,by
      intro z
      simp [affineFactors,PolynomialModule.eval_single]⟩
  | cons i L ih =>
    obtain ⟨f,hf⟩ := ih
    refine ⟨affineLift B f - (a i • f + parameter V (b i • f)),fun z ↦ ?_⟩
    rw [show affineFactors a b (i :: L) z =
      (X - C (a i + z * b i)) * affineFactors a b L z from rfl]
    rw [map_sub,map_add,eval_parameter,map_smul,map_smul,eval_affineLift hB,hf,
      map_mul,End.mul_apply,map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,
      LinearMap.sub_apply,LinearMap.smul_apply,End.one_apply,add_smul,mul_smul]

/-- Nonvanishing on the special fibre.

Blueprint: harish_chandra.factor_sections
-/
theorem factors_nonzero {x : ℂ} {a : ι → ℂ} (h : ∀ i, x ≠ a i) (b : ι → ℂ) (L : List ι) :
    (affineFactors a b L 0).eval x ≠ 0 := by
  induction L with
  | nil => simp [affineFactors]
  | cons i L ih =>
    rw [show affineFactors a b (i :: L) 0 =
      (X - C (a i + 0 * b i)) * affineFactors a b L 0 from rfl,
      eval_mul,eval_sub,eval_X,eval_C,zero_mul,add_zero]
    exact mul_ne_zero (sub_ne_zero.mpr (h i)) ih

/-- One choice works on an uncountable set.

Blueprint: harish_chandra.factor_sections
-/
theorem uncountable_choice [Countable ι] {D : Set ℂ} (hD : ¬D.Countable)
    (P : ℂ → ι → Prop) (h : ∀ z ∈ D, ∃ i, P z i) :
    ∃ i, ¬{z ∈ D | P z i}.Countable := by
  by_contra! hn
  apply hD
  refine (Set.countable_iUnion hn).mono ?_
  intro z hz
  obtain ⟨i,hi⟩ := h z hz
  exact Set.mem_iUnion.mpr ⟨i,hz,hi⟩

end Langlands.HarishChandra.Jacquet
