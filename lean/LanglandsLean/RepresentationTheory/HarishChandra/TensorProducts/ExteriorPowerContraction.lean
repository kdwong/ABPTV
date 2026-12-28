import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

/-! # Contraction of two exterior powers by a bilinear pairing -/

noncomputable section

open scoped BigOperators TensorProduct

namespace Langlands.RealCoveringGroups

variable {U W : Type*} [AddCommGroup U] [AddCommGroup W] [Module ℂ U] [Module ℂ W]

/-- The degree $(1,k)$ exterior coproduct.

Blueprint: harish_chandra.external_tensor_actions, unitary_shimura.type_c_mixed_exterior_tensor
-/
def exteriorPowerFirstFactor (k : ℕ) : (⋀[ℂ]^(k+1) U) →ₗ[ℂ] U ⊗[ℂ] (⋀[ℂ]^k U) :=
  exteriorPower.alternatingMapLinearEquiv <| AlternatingMap.alternatizeUncurryFin <|
    { toFun := fun u ↦ (TensorProduct.mk ℂ U (⋀[ℂ]^k U) u).compAlternatingMap
        (exteriorPower.ιMulti ℂ k)
      map_add' := by
        intro u v
        ext x
        simp
      map_smul' := by
        intro c u
        ext x
        simp }

/-- The coproduct is the alternating sum of the removed factors and the
corresponding exterior products of the remaining factors.

Blueprint: unitary_shimura.type_c_mixed_exterior_tensor
-/
theorem exteriorPowerFirstFactor_ιMulti (k : ℕ) (x : Fin (k + 1) → U) :
    exteriorPowerFirstFactor k (exteriorPower.ιMulti ℂ (k+1) x) =
      ∑ i : Fin (k + 1), (-1 : ℂ) ^ (i : ℕ) • (x i ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ k (i.removeNth x)) := by
  rw [exteriorPowerFirstFactor, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.alternatizeUncurryFin_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (-1 : ℤ) ^ (i : ℕ) • (x i ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ k (i.removeNth x)) = _
  rw [← Int.cast_smul_eq_zsmul ℂ]
  norm_cast

/-- The contraction of two exterior powers using the given bilinear pairing.

Blueprint: harish_chandra.external_tensor_actions, unitary_shimura.type_c_mixed_exterior_tensor
-/
def exteriorPowerContraction (p : U →ₗ[ℂ] W →ₗ[ℂ] ℂ) (k : ℕ) :
    (⋀[ℂ]^(k+1) U) ⊗[ℂ] (⋀[ℂ]^(k+1) W) →ₗ[ℂ] (⋀[ℂ]^k U) ⊗[ℂ] (⋀[ℂ]^k W) :=
  (TensorProduct.lid ℂ _).toLinearMap.comp <|
    (TensorProduct.map (TensorProduct.lift p) LinearMap.id).comp <|
      (TensorProduct.tensorTensorTensorComm ℂ U (⋀[ℂ]^k U) W (⋀[ℂ]^k W)).toLinearMap.comp <|
        TensorProduct.map (exteriorPowerFirstFactor k) (exteriorPowerFirstFactor k)

/-- The contraction pairs each removed factor with a removed factor of
the other wedge.

Blueprint: unitary_shimura.type_c_mixed_exterior_tensor
-/
theorem exteriorPowerContraction_ιMulti_tmul (p : U →ₗ[ℂ] W →ₗ[ℂ] ℂ) (k : ℕ)
    (x : Fin (k + 1) → U) (y : Fin (k + 1) → W) :
    exteriorPowerContraction p k
      (exteriorPower.ιMulti ℂ (k+1) x ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ (k+1) y) =
      ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), ((-1 : ℂ) ^ (i : ℕ) * (-1 : ℂ) ^ (j : ℕ) * p (x i) (y j)) •
        (exteriorPower.ιMulti ℂ k (i.removeNth x) ⊗ₜ[ℂ]
          exteriorPower.ιMulti ℂ k (j.removeNth y)) := by
  simp only [exteriorPowerContraction, LinearMap.comp_apply, TensorProduct.map_tmul,
    exteriorPowerFirstFactor_ιMulti, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, LinearEquiv.coe_coe,
    TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.lift.tmul, LinearMap.id_apply,
    TensorProduct.lid_tmul, smul_smul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [LinearMap.smul_apply, smul_eq_mul]
  congr 2
  ring

/-- Contraction commutes with the exterior actions of maps preserving
the pairing.

Blueprint: unitary_shimura.type_c_mixed_exterior_tensor
-/
theorem exteriorPowerContraction_comp_map
    (p : U →ₗ[ℂ] W →ₗ[ℂ] ℂ) (k : ℕ) (f : U →ₗ[ℂ] U) (g : W →ₗ[ℂ] W)
    (h : ∀ u w, p (f u) (g w) = p u w) :
    (exteriorPowerContraction p k).comp
      (TensorProduct.map (exteriorPower.map (k+1) f) (exteriorPower.map (k+1) g)) =
      (TensorProduct.map (exteriorPower.map k f) (exteriorPower.map k g)).comp
        (exteriorPowerContraction p k) := by
  let A := (exteriorPowerContraction p k).comp
    (TensorProduct.map (exteriorPower.map (k+1) f) (exteriorPower.map (k+1) g))
  let B := (TensorProduct.map (exteriorPower.map k f) (exteriorPower.map k g)).comp
    (exteriorPowerContraction p k)
  change A = B
  suffices ∀ (x : Fin (k + 1) → U) (y : Fin (k + 1) → W),
      A (exteriorPower.ιMulti ℂ (k+1) x ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ (k+1) y) =
      B (exteriorPower.ιMulti ℂ (k+1) x ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ (k+1) y) by
    apply TensorProduct.ext'
    intro u w
    have hy (x : Fin (k + 1) → U) :
        A (exteriorPower.ιMulti ℂ (k+1) x ⊗ₜ[ℂ] w) =
        B (exteriorPower.ιMulti ℂ (k+1) x ⊗ₜ[ℂ] w) := by
      let Fx := TensorProduct.mk ℂ (⋀[ℂ]^(k+1) U) (⋀[ℂ]^(k+1) W)
        (exteriorPower.ιMulti ℂ (k+1) x)
      have he : A.comp Fx = B.comp Fx := by
        rw [Submodule.linearMap_eq_iff_of_span_eq_top _ _
          (exteriorPower.ιMulti_span ℂ (k+1) W)]
        rintro ⟨_, y, rfl⟩
        exact this x y
      exact DFunLike.congr_fun he w
    let F := (TensorProduct.mk ℂ (⋀[ℂ]^(k+1) U) (⋀[ℂ]^(k+1) W)).flip w
    have he : A.comp F = B.comp F := by
      rw [Submodule.linearMap_eq_iff_of_span_eq_top _ _
        (exteriorPower.ιMulti_span ℂ (k+1) U)]
      rintro ⟨_, x, rfl⟩
      exact hy x
    exact DFunLike.congr_fun he u
  intro x y
  simp only [A, B, LinearMap.comp_apply, TensorProduct.map_tmul, exteriorPower.map_apply_ιMulti,
    exteriorPowerContraction_ιMulti_tmul, map_sum, map_smul, Function.comp_apply, h]
  rfl

end Langlands.RealCoveringGroups
