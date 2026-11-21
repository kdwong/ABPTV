import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.Analysis.Complex.Basic

/-!
# Scalar contractions of a compact symbol

A compact intertwiner with scalar evaluations against a separating family is the tensor product of an invariant symbol and the identity.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

variable {S V : Type*} [AddCommGroup S] [Module ℂ S] [AddCommGroup V] [Module ℂ V]

/-- Contraction of the first tensor factor by a linear functional.

Blueprint: unitary_shimura.distinguished_factor
-/
def tensorContractLeft (ℓ : Module.Dual ℂ S) : S ⊗[ℂ] V →ₗ[ℂ] V :=
  (TensorProduct.lid ℂ V).toLinearMap.comp (ℓ.rTensor V)

/-- Contraction of a pure tensor scales its second factor by evaluation.

Blueprint: unitary_shimura.distinguished_factor
-/
@[simp] theorem tensorContractLeft_tmul (ℓ : Module.Dual ℂ S) (s : S) (v : V) :
    tensorContractLeft ℓ (s ⊗ₜ[ℂ] v) = ℓ s • v := rfl

/-- Contractions of a compact intertwiner transform by conjugation when
the evaluating functionals transform by the dual action.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem tensorContractLeft_covariant {K : Type*} [Group K]
    (R : Representation ℂ K S) (μ : Representation ℂ K V)
    (a : μ.IntertwiningMap (R.tprod μ)) (t : K)
    (ℓ ℓ' : Module.Dual ℂ S) (hℓ : ℓ'.comp (R t) = ℓ) :
    ((tensorContractLeft ℓ').comp a.toLinearMap) * μ t =
      μ t * ((tensorContractLeft ℓ).comp a.toLinearMap) := by
  have h : (tensorContractLeft ℓ').comp ((R.tprod μ) t) = (μ t).comp (tensorContractLeft ℓ) := by
    apply TensorProduct.ext'
    intro s v
    have he : ℓ' (R t s) = ℓ s := DFunLike.congr_fun hℓ s
    simp only [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul,
      tensorContractLeft_tmul, he, map_smul]
  apply LinearMap.ext
  intro v
  change tensorContractLeft ℓ' (a (μ t v)) = μ t (tensorContractLeft ℓ (a v))
  rw [a.isIntertwining μ (R.tprod μ) t v]
  exact DFunLike.congr_fun h (a v)

private def contractRight (φ : Module.Dual ℂ V) : S ⊗[ℂ] V →ₗ[ℂ] S :=
  (TensorProduct.rid ℂ S).toLinearMap.comp (φ.lTensor S)

private theorem contractRight_tmul (φ : Module.Dual ℂ V) (s : S) (v : V) :
    contractRight φ (s ⊗ₜ[ℂ] v) = φ v • s := rfl

private theorem contractRight_pair (ℓ : Module.Dual ℂ S) (φ : Module.Dual ℂ V)
    (w : S ⊗[ℂ] V) : ℓ (contractRight φ w) = φ (tensorContractLeft ℓ w) := by
  have he : ℓ.comp (contractRight φ) = φ.comp (tensorContractLeft ℓ) := by
    apply TensorProduct.ext'
    intro s v
    simp only [LinearMap.comp_apply, contractRight_tmul, tensorContractLeft_tmul, map_smul, smul_eq_mul]
    exact mul_comm _ _
  exact DFunLike.congr_fun he w

private theorem eq_zero_of_contractRight {w : S ⊗[ℂ] V}
    (hw : ∀ φ : Module.Dual ℂ V, contractRight φ w = 0) : w = 0 := by
  classical
  let b := Module.Free.chooseBasis ℂ S
  let c := Module.Free.chooseBasis ℂ V
  let d := b.tensorProduct c
  have hcoord (i : Module.Free.ChooseBasisIndex ℂ S) (j : Module.Free.ChooseBasisIndex ℂ V) :
      d.coord (i, j) = (b.coord i).comp (contractRight (c.coord j)) := by
    apply TensorProduct.ext'
    intro s v
    simp only [d, Module.Basis.coord_apply, Module.Basis.tensorProduct_repr_tmul_apply,
      LinearMap.comp_apply, contractRight_tmul, map_smul, smul_eq_mul]
  apply d.repr.injective
  rw [map_zero]
  ext ⟨i, j⟩
  change d.coord (i, j) w = 0
  rw [hcoord, LinearMap.comp_apply, hw, map_zero]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- If every contraction in a separating family is scalar, the compact
intertwiner is the tensor product of an invariant vector and the identity.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_invariant_tensor_of_scalar_contractions
    {K L : Type*} [Group K] [Module.Finite ℂ V] [Nontrivial V]
    (R : Representation ℂ K S) (μ : Representation ℂ K V)
    (a : μ.IntertwiningMap (R.tprod μ))
    (A : L → Module.Dual ℂ S) (hA : ∀ s, (∀ l, A l s = 0) → s = 0)
    (hScalar : ∀ l, ∃ z : ℂ, ∀ v, tensorContractLeft (A l) (a v) = z • v) :
    ∃ s : S, (∀ t, R t s = s) ∧ ∀ v, a v = s ⊗ₜ[ℂ] v := by
  let b := Module.finBasis ℂ V
  let j : Fin (Module.finrank ℂ V) := ⟨0, Module.finrank_pos⟩
  let v₀ := b j
  let φ := b.coord j
  have hφ : φ v₀ = 1 := by simp [φ, v₀]
  let s := contractRight φ (a v₀)
  have hEval (l : L) (v : V) : tensorContractLeft (A l) (a v) = A l s • v := by
    obtain ⟨z, hz⟩ := hScalar l
    have hsz : A l s = z := by
      rw [show A l s = φ (tensorContractLeft (A l) (a v₀)) from contractRight_pair _ _ _,
        hz, map_smul, hφ, smul_eq_mul, mul_one]
    rw [hz, hsz]
  have hform (v : V) : a v = s ⊗ₜ[ℂ] v := by
    apply sub_eq_zero.mp
    apply eq_zero_of_contractRight
    intro ψ
    apply hA
    intro l
    rw [contractRight_pair, map_sub, hEval, tensorContractLeft_tmul, sub_self, map_zero]
  refine ⟨s, ?_, hform⟩
  intro t
  have he := a.isIntertwining μ (R.tprod μ) t v₀
  rw [hform, hform, Representation.tprod_apply, TensorProduct.map_tmul] at he
  let ψ := φ.comp (μ t⁻¹)
  have hψ : ψ (μ t v₀) = 1 := by
    change φ (μ t⁻¹ (μ t v₀)) = 1
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply, hφ]
  have h := congrArg (contractRight ψ) he
  rw [contractRight_tmul, contractRight_tmul, hψ, one_smul, one_smul] at h
  exact h.symm

end Langlands.RealCoveringGroups
