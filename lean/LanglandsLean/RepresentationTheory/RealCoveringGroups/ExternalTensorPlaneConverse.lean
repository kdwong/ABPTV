import LanglandsLean.RepresentationTheory.RealCoveringGroups.TensorProductRotationLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductCompactSpectrum
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationLevelRestriction

/-! The converse spectral bounds for paired and doubled compact rotations. -/

noncomputable section

open Module Representation
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

set_option Elab.async false

local instance planeConverseRealModule (T : Type*) [AddCommGroup T] [Module ℂ T] :
    Module ℝ T := Module.restrictScalars ℝ ℂ T
local instance planeConverseScalarTower (T : Type*) [AddCommGroup T] [Module ℂ T] :
    IsScalarTower ℝ ℂ T := IsScalarTower.restrictScalars ℝ ℂ T
local instance planeConverseTensorGroup (V W : Type*)
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] :
    AddCommGroup (V ⊗[ℂ] W) := TensorProduct.addCommGroup

section Rescaling

variable {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]

/-- Rescaling a smooth based curve rescales its actual tangent generator. -/
theorem rootCompactGenerator_time_mul (γ : ℝ → K)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hγ0 : γ 0 = 1) (c : ℝ) :
    rootCompactGenerator (I := I) (fun t ↦ γ (c * t)) (by simpa using hγ0) =
      c • rootCompactGenerator (I := I) γ hγ0 := by
  rw [rootCompactGenerator_eq_mfderiv, rootCompactGenerator_eq_mfderiv]
  have hc : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ ↦ c * t) 0
      (c • ContinuousLinearMap.id ℝ ℝ) := by
    have hh : (c • (id : ℝ → ℝ)) = (fun t : ℝ ↦ c * t) := by
      funext t
      rfl
    rw [← hh]
    exact ((hasFDerivAt_id (0 : ℝ)).const_smul c).hasMFDerivAt
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := I) (0 : ℝ)
    (show MDifferentiableAt 𝓘(ℝ, ℝ) I γ (c * 0) from
      hγ.mdifferentiableAt (by simp)) hc.mdifferentiableAt
  rw [hc.mfderiv, mul_zero] at hcomp
  change mfderiv 𝓘(ℝ, ℝ) I (γ ∘ (fun t : ℝ ↦ c * t)) 0 (1 : ℝ) =
    c • (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ))
  rw [hcomp]
  let v : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1
  change (mfderiv 𝓘(ℝ, ℝ) I γ 0) (c • v) =
    c • (mfderiv 𝓘(ℝ, ℝ) I γ 0 v)
  exact map_smul _ _ _

end Rescaling

section Product

variable {EL ER HL HR L R V W : Type*}
  [NormedAddCommGroup EL] [NormedSpace ℝ EL] [TopologicalSpace HL]
  [NormedAddCommGroup ER] [NormedSpace ℝ ER] [TopologicalSpace HR]
  {IL : ModelWithCorners ℝ EL HL} {IR : ModelWithCorners ℝ ER HR}
  [Group L] [TopologicalSpace L] [ChartedSpace HL L]
  [Group R] [TopologicalSpace R] [ChartedSpace HR R]
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]

set_option backward.isDefEq.respectTransparency false in
/-- The spectral bound on a doubled left rotation in an external tensor
is at most twice the left plane bound; the right representation is arbitrary. -/
theorem externalTensor_doubled_left_rotation_bound
    (ρ : Representation ℂ L V) (σ : Representation ℂ R W)
    (hρ : IsSmoothFiniteRepresentation (I := IL) inferInstance ρ)
    (hπ : IsSmoothFiniteRepresentation (I := IL.prod IR) inferInstance
      (Representation.tprod (ρ.comp (MonoidHom.fst L R)) (σ.comp (MonoidHom.snd L R))))
    (γ : ℝ → L) (hγ : ContMDiff 𝓘(ℝ, ℝ) IL ∞ γ) (hγ0 : γ 0 = 1)
    (c : ℝ)
    (hbound : ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance ρ hρ
      (rootCompactGenerator γ hγ0)).HasEigenvalue z → ‖z‖ ≤ c) :
    ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance _ hπ
      (rootCompactGenerator (I := IL.prod IR)
        (fun t : ℝ ↦ (γ (2 * t), (1 : R))) (by simp [hγ0]))).HasEigenvalue z →
      ‖z‖ ≤ 2 * c := by
  intro z hz
  have hs : ContMDiff 𝓘(ℝ, ℝ) IL ∞ (fun t : ℝ ↦ γ (2 * t)) :=
    hγ.comp (contMDiff_const.mul contMDiff_id)
  have he := hasEigenvalue_externalTensorProduct_left_rotation ρ σ hπ hρ
    (fun t : ℝ ↦ γ (2 * t)) hs (by simp [hγ0]) hz
  let B := imaginaryFiniteRepresentationDifferential inferInstance ρ hρ
    (rootCompactGenerator (I := IL) γ hγ0)
  have hdouble : imaginaryFiniteRepresentationDifferential inferInstance ρ hρ
      (rootCompactGenerator (I := IL) (fun t : ℝ ↦ γ (2 * t)) (by simp [hγ0])) = B + B := by
    rw [rootCompactGenerator_time_mul γ hγ hγ0]
    simp only [two_smul, imaginaryFiniteRepresentationDifferential,
      TensorProduct.tmul_add, map_add, B]
  rw [hdouble] at he
  obtain ⟨v, hv⟩ := he.exists_hasEigenvector
  have hv2 : (2 : ℂ) • B v = z • v := by
    simpa only [LinearMap.add_apply, two_smul] using hv.apply_eq_smul
  have hhalf : B v = (z / 2) • v := by
    calc
      B v = (2 : ℂ)⁻¹ • ((2 : ℂ) • B v) := by simp
      _ = (z / 2) • v := by rw [hv2, smul_smul]; congr 1; ring
  have hb := hbound (z / 2) (Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    ⟨Module.End.mem_eigenspace_iff.mpr hhalf, hv.2⟩)
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num] at hb
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hb |>.trans_eq (mul_comm c 2)

set_option backward.isDefEq.respectTransparency false in
/-- For periodic factor rotations, a bound for each factor gives the sum
of the two bounds for either relative orientation of the paired rotation. -/
theorem externalTensor_paired_rotation_bound_of_factor_bounds
    (ρ : Representation ℂ L V) (σ : Representation ℂ R W)
    (hρ : IsSmoothFiniteRepresentation (I := IL) inferInstance ρ)
    (hσ : IsSmoothFiniteRepresentation (I := IR) inferInstance σ)
    (hπ : IsSmoothFiniteRepresentation (I := IL.prod IR) inferInstance
      (Representation.tprod (ρ.comp (MonoidHom.fst L R)) (σ.comp (MonoidHom.snd L R))))
    (γ : ℝ → L) (η : ℝ → R)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IL ∞ γ) (hη : ContMDiff 𝓘(ℝ, ℝ) IR ∞ η)
    (hγ0 : γ 0 = 1) (hη0 : η 0 = 1)
    (hγadd : ∀ s t, γ (s + t) = γ s * γ t)
    (hηadd : ∀ s t, η (s + t) = η s * η t)
    (T : ℝ) (hT : T ≠ 0) (hγT : γ T = 1) (hηT : η T = 1)
    (cL cR : ℝ)
    (hL : ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance ρ hρ
      (rootCompactGenerator γ hγ0)).HasEigenvalue z → ‖z‖ ≤ cL)
    (hR : ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance σ hσ
      (rootCompactGenerator η hη0)).HasEigenvalue z → ‖z‖ ≤ cR)
    (d : ℝ) (hd : d = 1 ∨ d = -1) :
    let ξ : ℝ → L × R := fun t ↦ (γ t, η (d * t))
    let hξ0 : ξ 0 = 1 := by simp [ξ, hγ0, hη0]
    ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance _ hπ
      (rootCompactGenerator ξ hξ0)).HasEigenvalue z → ‖z‖ ≤ cL + cR := by
  intro ξ hξ0
  have hscale : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ ↦ d * t) :=
    contMDiff_const.mul contMDiff_id
  have hηd := hη.comp hscale
  have hηd0 : η (d * 0) = 1 := by simp [hη0]
  have hξ : ContMDiff 𝓘(ℝ, ℝ) (IL.prod IR) ∞ ξ := hγ.prodMk hηd
  have hadd (s t : ℝ) : ξ (s + t) = ξ s * ξ t := by
    apply Prod.ext
    · exact hγadd s t
    · change η (d * (s + t)) = η (d * s) * η (d * t)
      rw [mul_add, hηadd]
  have hηneg : η (-T) = 1 := by
    have hh := hηadd (-T) T
    simpa only [neg_add_cancel, hη0, hηT, mul_one] using hh.symm
  have hperiod : ξ T = 1 := by
    rcases hd with rfl | rfl <;> simp [ξ, hγT, hηT, hηneg]
  have hR' : ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance σ hσ
      (rootCompactGenerator (fun t : ℝ ↦ η (d * t)) hηd0)).HasEigenvalue z → ‖z‖ ≤ cR :=
    rotationSpectralNormBound_of_conjugate_time_sign inferInstance σ hσ η
      (fun t : ℝ ↦ η (d * t)) hη hηd hη0 hηd0 1 d hd
      (fun t ↦ by simp) cR hR
  apply rotationSpectralNormBound_tprod_of_period
    (ρ.comp (MonoidHom.fst L R)) (σ.comp (MonoidHom.snd L R))
    (hρ.comp _ contMDiff_fst) (hσ.comp _ contMDiff_snd) hπ ξ hξ hξ0 hadd T hT hperiod cL cR
  · intro z hz
    have heq := imaginaryFiniteRepresentationDifferential_comp_eq_of_curves inferInstance
      ρ hρ (MonoidHom.fst L R) contMDiff_fst γ ξ hγ hξ hγ0 hξ0 (fun _ ↦ rfl)
    rw [heq] at hz
    exact hL z hz
  · intro z hz
    have heq := imaginaryFiniteRepresentationDifferential_comp_eq_of_curves inferInstance
      σ hσ (MonoidHom.snd L R) contMDiff_snd (fun t : ℝ ↦ η (d * t)) ξ
      hηd hξ hηd0 hξ0 (fun _ ↦ rfl)
    rw [heq] at hz
    exact hR' z hz

end Product

end Langlands.RealCoveringGroups
