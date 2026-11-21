import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymmetricPowerPairing
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Symbol evaluation after complexification

The real points of a space with a nondegenerate bilinear form define a
separating family of evaluations of homogeneous symmetric tensors on
its complexification.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [Module.Finite ℝ W]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Diagonal evaluation by the real points separates the symmetric tensors
of the complexification and is covariant under real isometries.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_complexified_symbol_evaluation
    (B : LinearMap.BilinForm ℝ W) (hB : B.Nondegenerate) (n : ℕ) :
    let P := ℂ ⊗[ℝ] W
    ∃ A : W → Module.Dual ℂ (Sym[ℂ]^n P),
      (∀ x (v : Fin n → P), A x (SymmetricPower.tprod ℂ v) =
        ∏ i, B.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] x) (v i)) ∧
      (∀ s, (∀ x, A x s = 0) → s = 0) ∧
      ∀ (r : W →ₗ[ℝ] W), (∀ x y, B (r x) (r y) = B x y) →
        ∀ R : Sym[ℂ]^n P →ₗ[ℂ] Sym[ℂ]^n P,
          (∀ v : Fin n → P, R (SymmetricPower.tprod ℂ v) =
            SymmetricPower.tprod ℂ (r.baseChange ℂ ∘ v)) →
          ∀ x s, A (r x) (R s) = A x s := by
  classical
  intro P
  let b := Module.finBasis ℝ W
  let Bc := B.baseChange ℂ
  have hM : LinearMap.BilinForm.toMatrix (b.baseChange ℂ) Bc =
      (LinearMap.BilinForm.toMatrix b B).map (algebraMap ℝ ℂ) := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, Module.Basis.baseChange_apply, Matrix.map_apply]
    change B.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] b i) ((1 : ℂ) ⊗ₜ[ℝ] b j) =
      algebraMap ℝ ℂ (B (b i) (b j))
    rw [LinearMap.BilinForm.baseChange_tmul, one_mul, ← Algebra.algebraMap_eq_smul_one]
  have hdet : (LinearMap.BilinForm.toMatrix b B).det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hB
  have hBc : Bc.Nondegenerate := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (b.baseChange ℂ)).mpr (by
    rw [hM]
    change ((algebraMap ℝ ℂ).mapMatrix (LinearMap.BilinForm.toMatrix b B)).det ≠ 0
    rw [← RingHom.map_det, ← map_zero (algebraMap ℝ ℂ)]
    exact (FaithfulSMul.algebraMap_injective ℝ ℂ).ne hdet)
  let D := Bc.toDual hBc
  let bD := (b.baseChange ℂ).map D
  let j : W →ₗ[ℝ] P := TensorProduct.mk ℝ ℂ W 1
  let m : W →ₗ[ℤ] Module.Dual ℂ P := ((D.toLinearMap.restrictScalars ℝ).comp j).restrictScalars ℤ
  let L := LinearMap.range m
  have hbD (i : Fin (Module.finrank ℝ W)) : bD i ∈ L := by
    refine ⟨b i, ?_⟩
    change D ((1 : ℂ) ⊗ₜ[ℝ] b i) = ((b.baseChange ℂ).map D) i
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply]
  obtain ⟨E, hE, hsep⟩ := exists_symmetricPower_diagonal_evaluation (V := P) n
  let A (x : W) := E (D (j x))
  refine ⟨A, ?_, ?_, ?_⟩
  · intro x v
    exact hE (D (j x)) v
  · intro s hs
    apply hsep L bD hbD s
    intro f hf
    obtain ⟨x, rfl⟩ := hf
    exact hs x
  · intro r hr R hR x s
    change E (D (j (r x))) (R s) = E (D (j x)) s
    rw [symmetricPower_diagonal_evaluation_comp E hE (r.baseChange ℂ) R hR]
    have hc : (D (j (r x))).comp (r.baseChange ℂ) = D (j x) := by
      apply LinearMap.ext
      intro v
      induction v using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul c y =>
        change B.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] r x) (r.baseChange ℂ (c ⊗ₜ[ℝ] y)) =
          B.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] x) (c ⊗ₜ[ℝ] y)
        rw [LinearMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
          LinearMap.BilinForm.baseChange_tmul, hr]
    rw [hc]

end Langlands.RealCoveringGroups
