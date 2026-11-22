import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.OrthonormalCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.Factors
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RepresentationTheory.Basic

/-! # The original real reflection representation in Hermitian coordinates

Starting with a specified complexification of the real parameter space,
orthonormal coordinates construct the faithful real Cartan embedding and
the complete Weyl matrix representation. These are conclusions rather
than additional root-realization hypotheses. This belongs to task 11.
-/

noncomputable section

open Matrix Module
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

local notation "R[" S "," z "]" =>
  LinearMap.toMatrix' (normalizedWeylFactor (Matrix.toLin' S) z)

/-- A complexification of the real parameter representation determines
Hermitian coordinates, an injective real embedding, and the Weyl matrices
intertwining that embedding. Normalized simple factors are preserved. -/
theorem exists_reflection_orthonormal_coordinates
    {W X E : Type*} [Monoid W]
    [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (σ : Representation ℝ W X) (e : (ℂ ⊗[ℝ] X) ≃ₗ[ℂ] E)
    (c : InnerProductSpace.Core ℂ E) :
    let σc : Representation ℂ W (ℂ ⊗[ℝ] X) :=
      (Module.End.baseChangeHom ℝ ℂ X).toMonoidHom.comp σ
    ∃ (o : (Fin (Module.finrank ℂ E) → ℂ) ≃ₗ[ℂ] E)
      (ρ : W →* Matrix (Fin (Module.finrank ℂ E)) (Fin (Module.finrank ℂ E)) ℂ)
      (j : X →ₗ[ℝ] (Fin (Module.finrank ℂ E) → ℂ)),
      Function.Injective j ∧
      (∀ w x, ρ w *ᵥ j x = j (σ w x)) ∧
      (∀ x y, c.inner (o x) (o y) = star x ⬝ᵥ y) ∧
      (∀ x, o (j x) = e (1 ⊗ₜ[ℝ] x)) ∧
      ∀ w z x, o (R[ρ w,z] *ᵥ x) =
        normalizedWeylFactor ((e.conjAlgEquiv ℂ) (σc w)) z (o x) := by
  classical
  intro σc
  obtain ⟨o, ho⟩ := exists_orthonormal_coordinate_equiv c
  let p := e.trans o.symm
  let ρ : W →* Matrix (Fin (Module.finrank ℂ E)) (Fin (Module.finrank ℂ E)) ℂ :=
    LinearMap.toMatrixAlgEquiv'.toMonoidHom.comp ((p.conjAlgEquiv ℂ).toMonoidHom.comp σc)
  let t : X →ₗ[ℝ] ℂ ⊗[ℝ] X := TensorProduct.mk ℝ ℂ X 1
  let j := (p.toLinearMap.restrictScalars ℝ).comp t
  have ht : Function.Injective t := by
    let r := (TensorProduct.lid ℝ X).toLinearMap.comp (Complex.reLm.rTensor X)
    have hr : Function.LeftInverse r t := by
      intro x
      simp [r, t]
    exact hr.injective
  have hρ (w : W) (x : Fin (Module.finrank ℂ E) → ℂ) :
      ρ w *ᵥ x = p (σc w (p.symm x)) := by
    change LinearMap.toMatrix' ((p.conjAlgEquiv ℂ) (σc w)) *ᵥ x = _
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  refine ⟨o, ρ, j, p.injective.comp ht, ?_, ho, ?_, ?_⟩
  · intro w x
    rw [hρ]
    change p (σc w (p.symm (p (t x)))) = p (t (σ w x))
    rw [p.symm_apply_apply]
    congr 1
  · intro x
    change o (o.symm (e (1 ⊗ₜ[ℝ] x))) = _
    exact o.apply_symm_apply _
  · intro w z x
    have hact : o (ρ w *ᵥ x) = (e.conjAlgEquiv ℂ) (σc w) (o x) := by
      rw [hρ]
      change o (o.symm (e (σc w (e.symm (o x))))) = _
      rw [o.apply_symm_apply]
      rfl
    rw [LinearMap.toMatrix'_mulVec]
    change o ((1 + z)⁻¹ • (x + z • (ρ w *ᵥ x))) =
      (1 + z)⁻¹ • (o x + z • ((e.conjAlgEquiv ℂ) (σc w) (o x)))
    rw [map_smul, map_add, map_smul, hact]

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.exists_reflection_orthonormal_coordinates
