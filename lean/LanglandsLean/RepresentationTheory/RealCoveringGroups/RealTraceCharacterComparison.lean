import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixDeterminantCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponentialLocal
import LieGroups.ConnectedGeneration

/-!
# Equality of the original determinant characters from real traces

The comparison uses the actual differentials and the literal logarithmic
absolute determinants. Equality on original exponentials gives equality
on the connected original group.

`Multiplicative ℂ` writes additive character exponents as a group.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance traceCharacterRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {E H G ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G] [ConnectedSpace G]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- A real linear factorization of actual differential traces determines
the entire original determinant character on the connected group.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem matrix_det_eq_exp_of_real_trace_factorization
    (n : ι → ℕ) (m : ℕ)
    (ρ : ∀ j, G →* (Matrix (Fin (n j)) (Fin (n j)) ℂ)ˣ)
    (hρ : ∀ j, ContMDiff I 𝓘(ℝ, Matrix (Fin (n j)) (Fin (n j)) ℂ) ∞ (ρ j))
    (σ : G →* (Matrix (Fin m) (Fin m) ℂ)ˣ)
    (hσ : ContMDiff I 𝓘(ℝ, Matrix (Fin m) (Fin m) ℂ) ∞ σ)
    (Λ : (ι → ℝ) →ₗ[ℝ] ℝ)
    (htrace : ∀ X : GroupLieAlgebra I G,
      Matrix.trace (LieGroups.unitsLieAlgebraEquiv
        (LieGroups.homLieHom σ hσ X)) =
      (Λ (fun j ↦ (Matrix.trace (LieGroups.unitsLieAlgebraEquiv
        (LieGroups.homLieHom (ρ j) (hρ j) X))).re) : ℂ)) :
    ∀ g : G, (σ g : Matrix (Fin m) (Fin m) ℂ).det =
      Complex.exp (Λ (fun j ↦ (matrixLogAbsDetHom (ρ j) g).toAdd) : ℂ) := by
  let L : G →* Multiplicative ℂ := {
    toFun := fun g ↦ Multiplicative.ofAdd
      (Λ (fun j ↦ (matrixLogAbsDetHom (ρ j) g).toAdd) : ℂ)
    map_one' := by
      apply Multiplicative.toAdd.injective
      simp
      exact map_zero Λ
    map_mul' := fun x y ↦ by
      apply Multiplicative.toAdd.injective
      have hlog : (fun j ↦ (matrixLogAbsDetHom (ρ j) (x * y)).toAdd) =
          (fun j ↦ (matrixLogAbsDetHom (ρ j) x).toAdd) +
            (fun j ↦ (matrixLogAbsDetHom (ρ j) y).toAdd) := by
        funext j
        exact congrArg Multiplicative.toAdd (map_mul (matrixLogAbsDetHom (ρ j)) x y)
      change (Λ (fun j ↦ (matrixLogAbsDetHom (ρ j) (x * y)).toAdd) : ℂ) = _
      rw [hlog, map_add, Complex.ofReal_add]
      rfl }
  let χ : G →* ℂˣ := Matrix.GeneralLinearGroup.det.comp σ
  let ψ : G →* ℂˣ := Complex.expMonoidHom.toHomUnits.comp L
  have heq : χ.eqLocus ψ = ⊤ := by
    apply LieGroups.subgroup_eq_top_of_lieExp_mem (I := I)
    intro X
    change χ (LieGroups.lieExp X) = ψ (LieGroups.lieExp X)
    apply Units.ext
    change (σ (LieGroups.lieExp X) : Matrix (Fin m) (Fin m) ℂ).det =
      Complex.exp (Λ (fun j ↦
        (matrixLogAbsDetHom (ρ j) (LieGroups.lieExp X)).toAdd) : ℂ)
    have hσexp := matrix_det_lieGroupExp_smul I σ hσ X 1
    simp only [one_smul, Complex.ofReal_one, one_mul, lieGroupExp_eq_lieExp] at hσexp
    rw [hσexp]
    apply congrArg Complex.exp
    change Matrix.trace (LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieHom σ hσ X)) = _
    rw [htrace]
    apply congrArg (fun t : ℝ ↦ (t : ℂ))
    apply congrArg Λ
    funext j
    change ((LieGroups.unitsLieAlgebraEquiv.comp
      (LieGroups.homLieHom (ρ j) (hρ j))) X).trace.re = _
    simpa only [lieGroupExp_eq_lieExp] using
      (matrixLogAbsDetHom_lieGroupExp I (ρ j) (hρ j) X).symm
  intro g
  have h : χ g = ψ g := show g ∈ χ.eqLocus ψ from heq.symm ▸ Subgroup.mem_top g
  exact congrArg (fun z : ℂˣ ↦ (z : ℂ)) h

set_option backward.isDefEq.respectTransparency false in
/-- The same actual trace factorization makes the target determinant
trivial on the common kernel of the original source representations.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem matrix_det_eq_one_on_common_kernel_of_real_trace_factorization
    (n : ι → ℕ) (m : ℕ)
    (ρ : ∀ j, G →* (Matrix (Fin (n j)) (Fin (n j)) ℂ)ˣ)
    (hρ : ∀ j, ContMDiff I 𝓘(ℝ, Matrix (Fin (n j)) (Fin (n j)) ℂ) ∞ (ρ j))
    (σ : G →* (Matrix (Fin m) (Fin m) ℂ)ˣ)
    (hσ : ContMDiff I 𝓘(ℝ, Matrix (Fin m) (Fin m) ℂ) ∞ σ)
    (Λ : (ι → ℝ) →ₗ[ℝ] ℝ)
    (htrace : ∀ X : GroupLieAlgebra I G,
      Matrix.trace (LieGroups.unitsLieAlgebraEquiv
        (LieGroups.homLieHom σ hσ X)) =
      (Λ (fun j ↦ (Matrix.trace (LieGroups.unitsLieAlgebraEquiv
        (LieGroups.homLieHom (ρ j) (hρ j) X))).re) : ℂ))
    (g : G) (hg : ∀ j, ρ j g = 1) :
    (σ g : Matrix (Fin m) (Fin m) ℂ).det = 1 := by
  rw [matrix_det_eq_exp_of_real_trace_factorization I n m ρ hρ σ hσ Λ htrace]
  have hlog : (fun j ↦ (matrixLogAbsDetHom (ρ j) g).toAdd) = 0 := by
    funext j
    change Real.log ‖(ρ j g : Matrix (Fin (n j)) (Fin (n j)) ℂ).det‖ = 0
    rw [hg j, Units.val_one, Matrix.det_one, norm_one, Real.log_one]
  rw [hlog, map_zero, Complex.ofReal_zero, Complex.exp_zero]

end Langlands.RealCoveringGroups
