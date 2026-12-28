import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.AlternatingTrace
import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.DeterminantTrace

/-! # Normalizing the extremal tensor by evaluation -/

noncomputable section

open Module Langlands.RealCoveringGroups
open scoped TensorProduct

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {n : ℕ}


open Matrix

/-- Evaluation of the determinant functional on the alternating tensor.

Blueprint: harish_chandra.determinant_normalization
-/
theorem PairTensorPower.determinant_normalization (T : PairTensorPower P ρ σ n)
    (p : V →ₗ[ℂ] Fin n → ℂ) (f : Fin n → V)
    (hp : ∀ i j, p (f i) j = if i = j then 1 else 0) :
    T.linearForms.symm (detRowAlternating.compLinearMap p).toMultilinearMap
      ((n.factorial : ℂ)⁻¹ • T.pure.alternatization f) = 1 := by
  let F : V [⋀^Fin n]→ₗ[ℂ] ℂ := detRowAlternating.compLinearMap p
  let l := T.linearForms.symm F.toMultilinearMap
  have hl : l.compMultilinearMap T.pure = F.toMultilinearMap :=
    T.linearForms.apply_symm_apply _
  have he : l.compAlternatingMap T.pure.alternatization = n.factorial • F := by
    rw [← LinearMap.compMultilinearMap_alternatization,hl,AlternatingMap.coe_alternatization,
      Fintype.card_fin]
  have hF : F f = 1 := by
    have hI : Matrix.of (fun i j ↦ p (f i) j) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      exact (hp i j).trans Matrix.one_apply.symm
    change (Matrix.of (fun i j ↦ p (f i) j)).det = 1
    rw [hI,Matrix.det_one]
  change l (_ • _) = _
  rw [map_smul,← LinearMap.compAlternatingMap_apply,he,AlternatingMap.smul_apply,hF,
    ← Nat.cast_smul_eq_nsmul ℂ,smul_eq_mul,smul_eq_mul,mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

end Langlands.HarishChandra
