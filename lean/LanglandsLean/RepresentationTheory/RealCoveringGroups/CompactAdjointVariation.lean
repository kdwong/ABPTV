import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupAdjointCubic
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-! # Continuity and first variation of the adjoint action -/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {E H G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

local instance compactAdjointVariationRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local notation "𝔤" => GroupLieAlgebra I G
local notation "IA" => 𝓘(ℝ, A)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- A smooth realization with injective differential gives continuity of
adjoint orbits and the bracket derivative along each exponential line.

Blueprint: unitary_shimura.compact_adjoint_variation
-/
theorem continuous_lieAdjoint_and_hasDerivAt_of_injective_differential
    (ρ : G →* Aˣ) (hρ : ContMDiff I IA ∞ ρ)
    (hρi : Function.Injective (LieGroups.homLieDifferential (I := I) (J := IA) ρ)) :
    (∀ X : 𝔤, Continuous (fun g : G ↦ (LieGroups.lieAdjoint (I := I) g X : E))) ∧
      ∀ Z X : 𝔤, HasDerivAt
        (fun t : ℝ ↦ (LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) (t • Z)) X : E))
        ((⁅Z, X⁆ : 𝔤) : E) 0 := by
  let d := (LieGroups.unitsLieAlgebraEquiv (A := A)).toLieHom.comp (LieGroups.homLieHom ρ hρ)
  let D₀ : E →ₗ[ℝ] A := d.toLinearMap
  let D : E →L[ℝ] A := D₀.toContinuousLinearMap
  have hD : Function.Injective D := (LieGroups.unitsLieAlgebraEquiv (A := A)).injective.comp hρi
  have hRange : IsClosed (Set.range (D : E → A)) :=
    (D₀.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hD)).isClosed_range
  have hComplement : D.range.ClosedComplemented := by
    change D₀.range.ClosedComplemented
    exact Submodule.ClosedComplemented.of_finiteDimensional _
  obtain ⟨P, hP⟩ :=
    ContinuousLinearMap.HasLeftInverse.of_injective_of_isClosed_range_of_closedComplement_range
      hD hRange hComplement
  have hAdj (g : G) (X : 𝔤) :
      D (LieGroups.lieAdjoint (I := I) g X) = (ρ g : A) * D X * (ρ g⁻¹ : A) := by
    change LieGroups.unitsLieAlgebraEquiv
      (LieGroups.homLieDifferential (I := I) (J := IA) ρ (LieGroups.lieAdjoint (I := I) g X)) = _
    rw [LieGroups.homLieDifferential_adjoint ρ hρ, unitsLieAlgebraEquiv_lieAdjoint]
    rw [map_inv]
    rfl
  have hAdj' (g : G) (X : 𝔤) :
      @Eq E (LieGroups.lieAdjoint (I := I) g X) (P ((ρ g : A) * D X * (ρ g⁻¹ : A))) :=
    (hP _).symm.trans (congrArg P (hAdj g X))
  constructor
  · intro X
    have hρc : Continuous (fun g : G ↦ (ρ g : A)) :=
      (Units.contMDiff_val (𝕜 := ℝ) (R := A) (n := ∞)).continuous.comp hρ.continuous
    have hρci : Continuous (fun g : G ↦ (ρ g⁻¹ : A)) :=
      hρc.comp (contMDiff_inv I ∞).continuous
    simp_rw [hAdj']
    exact P.continuous.comp ((hρc.mul continuous_const).mul hρci)
  · intro Z X
    have hexp (t : ℝ) : (ρ (lieGroupExp (I := I) (t • Z)) : A) =
        NormedSpace.exp (t • D Z) := by
      rw [lieGroupExp_naturality ρ hρ, units_val_lieGroupExp]
      change NormedSpace.exp (D (t • Z)) = _
      rw [map_smul]
    have hexpInv (t : ℝ) : (ρ (lieGroupExp (I := I) (t • Z))⁻¹ : A) =
        NormedSpace.exp (t • (-D Z)) := by
      rw [← lieGroupExp_neg, ← neg_smul, hexp, neg_smul, smul_neg]
    have hcurve (t : ℝ) : @Eq E (LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) (t • Z)) X)
        (P (NormedSpace.exp (t • D Z) * D X * NormedSpace.exp (t • (-D Z)))) := by
      rw [hAdj', hexp, hexpInv]
    have hbr : D (⁅Z, X⁆ : 𝔤) = D Z * D X - D X * D Z := d.map_lie Z X
    have hd : HasDerivAt (fun t : ℝ ↦
        NormedSpace.exp (t • D Z) * D X * NormedSpace.exp (t • (-D Z)))
        (D Z * D X - D X * D Z) 0 := by
      have h := ((hasDerivAt_exp_smul_const (D Z) (0 : ℝ)).mul_const (D X)).mul
        (hasDerivAt_exp_smul_const (-D Z) (0 : ℝ))
      change HasDerivAt (fun t : ℝ ↦
        NormedSpace.exp (t • D Z) * D X * NormedSpace.exp (t • (-D Z))) _ 0 at h
      simpa only [zero_smul, NormedSpace.exp_zero, mul_one, one_mul, mul_neg, sub_eq_add_neg] using h
    have h := P.hasFDerivAt.comp_hasDerivAt 0 hd
    change HasDerivAt (fun t : ℝ ↦
      P (NormedSpace.exp (t • D Z) * D X * NormedSpace.exp (t • (-D Z))))
      (P (D Z * D X - D X * D Z)) 0 at h
    rw [← hbr, hP] at h
    exact (funext hcurve).symm ▸ h

end Langlands.RealCoveringGroups
