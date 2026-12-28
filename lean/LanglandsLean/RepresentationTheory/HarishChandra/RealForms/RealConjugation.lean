import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealDirectionsSpan
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Analysis.Complex.Basic

/-! # The real form of a complexified Lie algebra -/

noncomputable section

open scoped TensorProduct ComplexConjugate

namespace Langlands.HarishChandra

variable (V : Type*) [AddCommGroup V] [Module ℝ V]

/-- Canonical conjugation on the complexification of a real vector space.

Blueprint: harish_chandra.real_conjugation
-/
def realConjugation : (ℂ ⊗[ℝ] V) →ₗ⋆[ℂ] (ℂ ⊗[ℝ] V) := by
  let f : (ℂ ⊗[ℝ] V) →ₗ[ℝ] (ℂ ⊗[ℝ] V) :=
    TensorProduct.map Complex.conjAe.toLinearMap LinearMap.id
  have ht (c : ℂ) (v : V) : f (c ⊗ₜ[ℝ] v) = (conj c) ⊗ₜ[ℝ] v := rfl
  refine ⟨f.toAddHom,fun c x ↦ ?_⟩
  change f (c • x) = conj c • f x
  induction x using TensorProduct.induction_on with
  | zero => rw [smul_zero,map_zero,smul_zero]
  | add x y hx hy => rw [smul_add,map_add,map_add,hx,hy,smul_add]
  | tmul z v =>
    rw [TensorProduct.smul_tmul',ht,ht,TensorProduct.smul_tmul',smul_eq_mul,smul_eq_mul,map_mul]

variable {V}

/-- Canonical conjugation on a pure tensor.

Blueprint: harish_chandra.real_conjugation_fixed
-/
theorem realConjugation_tmul (z : ℂ) (v : V) :
    realConjugation V (z ⊗ₜ[ℝ] v) = conj z ⊗ₜ[ℝ] v := rfl

/-- The scalar conjugation squares to the identity.

Blueprint: harish_chandra.real_conjugation_fixed
-/
theorem realConjugation_involutive : Function.Involutive (realConjugation V) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul z v => rw [realConjugation_tmul,realConjugation_tmul,starRingEnd_self_apply]

/-- The fixed elements are precisely the real directions.

Blueprint: harish_chandra.real_conjugation_fixed
-/
theorem realConjugation_fixed (x : ℂ ⊗[ℝ] V) :
    realConjugation V x = x ↔ x ∈ Set.range fun v : V ↦ (1 : ℂ) ⊗ₜ[ℝ] v := by
  have ht (w : ℂ ⊗[ℝ] V) : ∃ v : V, (1 : ℂ) ⊗ₜ[ℝ] v = w + realConjugation V w := by
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0,by simp⟩
    | add x y hx hy =>
      obtain ⟨v,hv⟩ := hx
      obtain ⟨u,hu⟩ := hy
      exact ⟨v+u,by rw [TensorProduct.tmul_add,hv,hu,map_add,add_add_add_comm]⟩
    | tmul z v =>
      refine ⟨(2 * z.re) • v,?_⟩
      rw [realConjugation_tmul,← TensorProduct.add_tmul,Complex.add_conj,TensorProduct.tmul_smul,
        TensorProduct.smul_tmul',Complex.real_smul,mul_one]
  constructor
  · intro hx
    obtain ⟨v,hv⟩ := ht x
    exact ⟨(2 : ℝ)⁻¹ • v,by
      change (1 : ℂ) ⊗ₜ[ℝ] ((2 : ℝ)⁻¹ • v) = x
      rw [TensorProduct.tmul_smul,hv,hx,← two_smul ℝ x,inv_smul_smul₀ two_ne_zero]⟩
  rintro ⟨v,rfl⟩
  rw [realConjugation_tmul,map_one]

open LieAlgebra.ExtendScalars

/-- The real structure respects the complexified Lie bracket.

Blueprint: harish_chandra.real_conjugation_fixed
-/
theorem realConjugation_lie {g : Type*} [LieRing g] [LieAlgebra ℝ g] (X Y : ℂ ⊗[ℝ] g) :
    realConjugation g ⁅X,Y⁆ = ⁅realConjugation g X,realConjugation g Y⁆ := by
  induction X using TensorProduct.induction_on with
  | zero => rw [zero_lie,map_zero,zero_lie]
  | add X Z hx hz => rw [add_lie,map_add,map_add,add_lie,hx,hz]
  | tmul z v =>
    let A := LieAlgebra.ad ℂ (ℂ ⊗[ℝ] g) (z ⊗ₜ[ℝ] v)
    let B := LieAlgebra.ad ℂ (ℂ ⊗[ℝ] g) (realConjugation g (z ⊗ₜ[ℝ] v))
    change realConjugation g (A Y) = B (realConjugation g Y)
    induction Y using TensorProduct.induction_on with
    | zero => rw [map_zero,map_zero,map_zero]
    | add X Y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | tmul w u =>
      unfold A B
      simp only [LieAlgebra.ad_apply,bracket_tmul,realConjugation_tmul,map_mul]

end Langlands.HarishChandra
