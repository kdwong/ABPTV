import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalNormalizedInducingDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.VectorCharacterRootDifferential
import Mathlib.Tactic

/-!
# Original normalized inducing differentials on the full positive-root sum

The actual original Borel image supplies tangent preimages of the actual
original Cartan regular direction and every original positive root space.
The original logarithm differential annihilates brackets and hence those
nonzero generalized root tangents. The actual original normalized left
differential, and the original Lie identity evaluation, therefore vanish.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

local instance originalRootFiniteDimensional
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group G] [TopologicalSpace G] [ChartedSpace H G] :
    FiniteDimensional ℝ (GroupLieAlgebra I G) := by
  change FiniteDimensional ℝ E
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero homomorphism from the original real matrix sl2 has an
actual nonzero upper-root vector.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem sl2Hom_upper_ne_zero_of_ne_zero
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L) (hφ : φ ≠ 0) : φ sl2E ≠ 0 := by
  intro he
  have hh : φ sl2H = 0 := by
    rw [← sl2_isSl2Triple.lie_e_f, φ.map_lie, he, zero_lie]
  have hf₂ : (2 : ℝ) • φ sl2F = 0 := by
    have h := congrArg φ sl2_isSl2Triple.lie_h_f_nsmul
    simp only [φ.map_lie, map_neg, map_nsmul, hh, zero_lie] at h
    simpa only [neg_eq_zero, two_nsmul, two_smul] using h.symm
  have hf : φ sl2F = 0 := (smul_eq_zero.mp hf₂).resolve_left (by norm_num)
  apply normalizedRootGenerator_ne_zero φ hφ
  rw [normalizedRootGenerator_eq, he, hf, sub_self]

local instance originalPositiveInducingRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

section OriginalPositive

variable {E H EB HB G A M D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] [T2Space G]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
  [FiniteDimensional ℝ EB] [TopologicalSpace HB]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [Group M] [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
  (B K : Subgroup G) (IB : ModelWithCorners ℝ EB HB)
  [ChartedSpace HB B] [LieGroup IB ∞ B] [BoundarylessManifold IB B]
  (hB : ContMDiff IB I ∞ (B.subtype : B → G))
  (R : G →* Dˣ) (hR : ContMDiff I 𝓘(ℝ, D) ∞ R) (hRi : Function.Injective R)
  (a : LieSubalgebra ℝ (GroupLieAlgebra I G))
  [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra I G)]
  (H₀ : a) (hreg : ∀ β : a.root, β.1 H₀ ≠ 0)
  (hBimage : (LieGroups.homLieDifferential (I := IB) (J := I) B.subtype).toLinearMap.range = a.toSubmodule ⊔
      (⨆ β : {β : a.root // 0 < β.1 H₀},
        (rootSpace a (β.1.1 : a → ℝ)).toSubmodule))
  (m : B →* M) (logA : B →* Multiplicative A)
  (hlog : ContMDiff IB 𝓘(ℝ, A) ∞ (fun b : B ↦ (logA b).toAdd))
  (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)

set_option quotPrecheck false in
local notation "N" => (⨆ β : {β : a.root // 0 < β.1 H₀},
  (rootSpace a (β.1.1 : a → ℝ)).toSubmodule)
local notation "P" => normalizedPrincipalSeries I B K m logA
  (Representation.trivial ℂ M ℂ) roots ν

include hB hR hRi hreg hBimage hlog

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4300000 in
/-- The actual original normalized left inducing differential vanishes
on the full original positive generalized root sum at every original
group point. Original logarithm vanishing is derived from brackets.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_normalizedPrincipalSeries_positiveRootSum_differential_zero
    (f : (P).toSubmodule) (X : GroupLieAlgebra I G) (hX : X ∈ N) (g : G) :
    mfderiv I 𝓘(ℝ, ℂ) (fun h : G ↦ f.val.val (h * g)) 1 X = 0 := by
  classical
  let j := LieGroups.homLieHom (I := IB) (J := I) B.subtype hB
  let Dlog : GroupLieAlgebra IB B →ₗ[ℝ] A :=
    (mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1).toLinearMap
  have hja : j.toLinearMap.range = a.toSubmodule ⊔ N := hBimage
  have hN : N ≤ j.toLinearMap.range := by rw [hja]; exact le_sup_right
  have hHmem : (H₀ : GroupLieAlgebra I G) ∈ j.toLinearMap.range := by
    rw [hja]
    exact (le_sup_left : a.toSubmodule ≤ a.toSubmodule ⊔ N) H₀.property
  obtain ⟨Y₀, hY₀⟩ := hHmem
  change j Y₀ = (H₀ : GroupLieAlgebra I G) at hY₀
  let RB := R.comp B.subtype
  have hRB : ContMDiff IB 𝓘(ℝ, D) ∞ RB := hR.comp hB
  have hRBi : Function.Injective RB := hRi.comp Subtype.val_injective
  let : Finite RB.ker := by rw [MonoidHom.ker_eq_bot RB hRBi]; infer_instance
  have hRBd : Function.Injective (LieGroups.homLieDifferential
      (I := IB) (J := 𝓘(ℝ, D)) RB) := injective_mfderiv_of_finite_ker RB hRB
  have hj : Function.Injective j := by
    intro Y Z hYZ
    apply hRBd
    change (LieGroups.homLieHom RB hRB) Y = (LieGroups.homLieHom RB hRB) Z
    have hcomp := LieGroups.homLieHom_comp B.subtype R hB hR
    rw [hcomp]
    exact congrArg (LieGroups.homLieHom R hR) hYZ
  have hDlog (Y Z : GroupLieAlgebra IB B) : Dlog ⁅Y, Z⁆ = 0 :=
    vectorCharacter_mfderiv_lie_eq_zero IB RB hRB hRBd logA hlog Y Z
  let l : GroupLieAlgebra I G →L[ℝ] ℂ :=
    mfderiv I 𝓘(ℝ, ℂ) (fun h : G ↦ f.val.val (h * g)) 1
  have hker : N ≤ l.toLinearMap.ker := by
    refine iSup_le fun β ↦ ?_
    intro Z hZ
    have hZN : Z ∈ N :=
      (le_iSup_of_le β le_rfl : (rootSpace a (β.1.1 : a → ℝ)).toSubmodule ≤ N) hZ
    obtain ⟨YB, hYB⟩ := hN hZN
    change j YB = Z at hYB
    have hYroot : j YB ∈ rootSpace a (β.1.1 : a → ℝ) := hYB.symm ▸ hZ
    have hz := linearCharacter_eq_zero_of_ambient_rootSpace Dlog hDlog j hj
      a H₀ Y₀ hY₀ (β.1.1 : a → ℝ) (hreg β.1) YB hYroot
    have hd := original_normalizedInducing_left_differential I B K IB hB
      m logA hlog roots ν f YB g
    change l (j YB) =
      (ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ β ∈ roots, β))
        (Dlog YB) * f.val.val g at hd
    rw [hYB, hz, map_zero, zero_mul] at hd
    exact hd
  exact hker hX

set_option backward.isDefEq.respectTransparency false in
/-- The original normalized principal-series Lie action at the original
identity vanishes on the full actual original positive-root sum.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_normalizedPrincipalSeries_positiveRootSum_identity_zero
    (f : (P).toSubmodule) (X : GroupLieAlgebra I G) (hX : X ∈ N) :
    (normalizedPrincipalSeriesLieAction I B K m logA (Representation.trivial ℂ M ℂ)
      roots ν (1 ⊗ₜ[ℝ] X) f).val.val (1 : G) = 0 := by
  let f' : (smoothFiniteCoinducedSubrepresentation I K.subtype B.subtype
      (normalizedInducingRepresentation m logA (Representation.trivial ℂ M ℂ)
        roots ν)).toSubmodule := f
  have heval := differentiatedInducedAction_tmul_apply (I := I) K.subtype B.subtype
    (normalizedInducingRepresentation m logA (Representation.trivial ℂ M ℂ) roots ν)
      (1 : ℂ) X f' (1 : G)
  change (normalizedPrincipalSeriesLieAction I B K m logA
    (Representation.trivial ℂ M ℂ) roots ν (1 ⊗ₜ[ℝ] X) f).val.val (1 : G) =
      (1 : ℂ) • rightTranslationDerivative I X f.val.val (1 : G) at heval
  rw [one_smul] at heval
  apply heval.trans
  change mfderiv I 𝓘(ℝ, ℂ) (fun t : G ↦ f.val.val (1 * t)) 1 X = 0
  have hfun : (fun t : G ↦ f.val.val (1 * t)) = (fun t : G ↦ f.val.val (t * 1)) := by
    funext t
    rw [one_mul, mul_one]
  rw [hfun]
  exact
    original_normalizedPrincipalSeries_positiveRootSum_differential_zero I B K IB hB
      R hR hRi a H₀ hreg hBimage m logA hlog roots ν f X hX (1 : G)

end OriginalPositive

end Langlands.RealCoveringGroups
