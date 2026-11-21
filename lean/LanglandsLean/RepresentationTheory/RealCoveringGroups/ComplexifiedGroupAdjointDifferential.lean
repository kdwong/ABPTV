import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedGroupAdjoint
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactAdjointVariation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationDifferential

/-!
# Differentiation of the complexified adjoint representation

Home entry: `unitary_shimura.parabolic_compact_differential`.
-/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

local instance adjointDifferentialRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {E H G F J K B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace J] {IK : ModelWithCorners ℝ F J}
  [Group K] [TopologicalSpace K] [ChartedSpace J K] [LieGroup IK ∞ K]
  [BoundarylessManifold IK K] [T2Space K]
  [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

set_option backward.isDefEq.respectTransparency false in
private theorem mfderiv_lieAdjoint_comp_apply
    (r : G →* Bˣ) (hr : ContMDiff I 𝓘(ℝ, B) ∞ r)
    (hri : Function.Injective (LieGroups.homLieDifferential (I := I) (J := 𝓘(ℝ, B)) r))
    (j : K →* G) (hj : ContMDiff IK I ∞ j)
    (Z : GroupLieAlgebra IK K) (X : GroupLieAlgebra I G) :
    @Eq E (mfderiv (M' := E) IK 𝓘(ℝ, E) (fun k : K ↦ (LieGroups.lieAdjoint (I := I) (j k) X : E)) 1 Z)
      (⁅LieGroups.homLieDifferential (I := IK) (J := I) j Z, X⁆ : GroupLieAlgebra I G) := by
  let A : K → E := fun k ↦ LieGroups.lieAdjoint (I := I) (j k) X
  let γ : ℝ → K := fun t ↦ lieGroupExp (I := IK) (t • Z)
  let z := LieGroups.homLieDifferential (I := IK) (J := I) j Z
  have hγ₀ : γ 0 = 1 := by simp [γ, lieGroupExp_zero]
  have hγ' : mfderiv 𝓘(ℝ, ℝ) IK γ 0 (1 : ℝ) = Z := mfderiv_lieGroupExp_smul_zero Z
  have hγ := (contMDiff_lieGroupExp_smul (I := IK) Z).mdifferentiableAt (x := (0 : ℝ)) (by simp)
  have hA := ((contMDiff_lieAdjoint_apply (I := I) X).comp hj).mdifferentiableAt
    (x := (1 : K)) (by simp)
  have hchain := mfderiv_comp_apply_of_eq (0 : ℝ) hA hγ hγ₀ (1 : ℝ)
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (A ∘ γ) 0 (1 : ℝ) =
    mfderiv IK 𝓘(ℝ, E) A 1 (mfderiv 𝓘(ℝ, ℝ) IK γ 0 (1 : ℝ)) at hchain
  rw [hγ'] at hchain
  have he : A ∘ γ = fun t : ℝ ↦ LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) (t • z)) X := by
    funext t
    change (LieGroups.lieAdjoint (I := I) (j (lieGroupExp (I := IK) (t • Z))) X : E) = _
    rw [lieGroupExp_naturality j hj]
    change (LieGroups.lieAdjoint (I := I)
      (lieGroupExp (I := I) (LieGroups.homLieDifferential (I := IK) (J := I) j (t • Z))) X : E) = _
    rw [map_smul]
  have h := (continuous_lieAdjoint_and_hasDerivAt_of_injective_differential r hr hri).2 z X
  rw [he, mfderiv_eq_fderiv, h.hasFDerivAt.fderiv] at hchain
  let w : GroupLieAlgebra I G := ⁅z, X⁆
  change @Eq E ((1 : ℝ) • w) (mfderiv IK 𝓘(ℝ, E) A 1 Z) at hchain
  rw [one_smul] at hchain
  exact hchain.symm

set_option backward.isDefEq.respectTransparency false in
/-- For an ambient smooth realization with injective differential, the
infinitesimal complexified adjoint action along a smooth group
homomorphism is bracket with the image of the tangent vector.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem finiteRepresentationDifferential_complexifiedGroupAdjoint
    (r : G →* Bˣ) (hr : ContMDiff I 𝓘(ℝ, B) ∞ r)
    (hri : Function.Injective (LieGroups.homLieDifferential (I := I) (J := 𝓘(ℝ, B)) r))
    (j : K →* G) (hj : ContMDiff IK I ∞ j)
    (hA : Module.Finite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (hα : IsSmoothFiniteRepresentation (I := IK) hA (complexifiedGroupAdjoint (I := I) j))
    (Z : GroupLieAlgebra IK K) (Y : ℂ ⊗[ℝ] GroupLieAlgebra I G) :
    finiteRepresentationDifferential hA (complexifiedGroupAdjoint (I := I) j) hα Z Y =
      ⁅(1 : ℂ) ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IK) (J := I) j Z, Y⁆ := by
  let A := ℂ ⊗[ℝ] GroupLieAlgebra I G
  let := hA
  let e := (Module.finBasis ℂ A).equivFun
  let z := LieGroups.homLieDifferential (I := IK) (J := I) j Z
  induction Y using TensorProduct.induction_on with
  | zero =>
    exact (map_zero _).trans (lie_zero ((1 : ℂ) ⊗ₜ[ℝ] z)).symm
  | add Y Y' hY hY' =>
    change finiteRepresentationDifferential hA (complexifiedGroupAdjoint (I := I) j) hα Z (Y + Y') =
      ⁅(1 : ℂ) ⊗ₜ[ℝ] z, Y + Y'⁆
    rw [map_add, hY, hY']
    exact (lie_add ((1 : ℂ) ⊗ₜ[ℝ] z) Y Y').symm
  | tmul c X =>
    let T₀ : E →ₗ[ℝ] (Fin (Module.finrank ℂ A) → ℂ) :=
      (e.toLinearMap.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ (GroupLieAlgebra I G) c)
    let T := T₀.toContinuousLinearMap
    let a : K → E := fun k ↦ LieGroups.lieAdjoint (I := I) (j k) X
    have ha : MDifferentiableAt IK 𝓘(ℝ, E) a (1 : K) :=
      ((contMDiff_lieAdjoint_apply (I := I) X).comp hj).mdifferentiableAt (by simp)
    have hT := T.hasFDerivAt (x := a 1)
    have hd := mfderiv_comp_apply_of_eq (1 : K) hT.hasMFDerivAt.mdifferentiableAt ha
      (show a 1 = a 1 from rfl) Z
    rw [hT.hasMFDerivAt.mfderiv, mfderiv_lieAdjoint_comp_apply r hr hri j hj Z X] at hd
    apply e.injective
    rw [finiteRepresentationDifferential_apply,
      finiteOrbitDerivative_map hA (complexifiedGroupAdjoint (I := I) j) e hα]
    change mfderiv IK 𝓘(ℝ, _) (T ∘ a) 1 Z = e ⁅(1 : ℂ) ⊗ₜ[ℝ] z, c ⊗ₜ[ℝ] X⁆
    rw [hd, LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
    rfl

end Langlands.RealCoveringGroups
