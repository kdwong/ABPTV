import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBProductPetiteDichotomy

/-! The factors of a pseudospherical compact representation in type B. -/

noncomputable section

open Matrix Module Representation RealCoveringGroup
open scoped ContDiff Manifold TensorProduct MonoidAlgebra Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async false
attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

local instance halfProductRealModule (T : Type*) [AddCommGroup T] [Module ℂ T] :
    Module ℝ T := Module.restrictScalars ℝ ℂ T
local instance halfProductScalarTower (T : Type*) [AddCommGroup T] [Module ℂ T] :
    IsScalarTower ℝ ℂ T := IsScalarTower.restrictScalars ℝ ℂ T
local instance halfProductTensorGroup (V W : Type*)
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] :
    AddCommGroup (V ⊗[ℂ] W) := TensorProduct.addCommGroup

variable {n : ℕ} {L R V W : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]

local notation "Jₗ" => Fin (n + 2)
local notation "Jᵣ" => Fin (n + 1)
local notation "Uₗ" => (Fin 2 ⊕ Fin (Fintype.card Jₗ - 2)) ≃ Jₗ
local notation "Uᵣ" => (Fin 2 ⊕ Fin (Fintype.card Jᵣ - 2)) ≃ Jᵣ
local notation "Sₗ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Jₗ ℝ)
local notation "Sᵣ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Jᵣ ℝ)
local notation "Iₗ" => 𝓘(ℝ, ↥Sₗ)
local notation "Iᵣ" => 𝓘(ℝ, ↥Sᵣ)

set_option backward.isDefEq.respectTransparency false in
/-- For the pseudospherical bound, integrality and the doubled short curve
force the left factor to be trivial. The right factor retains bound one half. -/
theorem typeBCoveredProduct_pseudospherical_factors
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 2)) ℝ) L)
    (hpL : IsCoveringMap (CL.proj : L → Matrix.specialOrthogonalGroup (Fin (n + 2)) ℝ))
    (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
    (hpR : IsCoveringMap (CR.proj : R → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
    (ρ : Representation ℂ L V) (σ : Representation ℂ R W)
    [IsIrreducible ρ] [IsIrreducible σ] (hzL : ρ CL.z = 1) (eL : Uₗ) :
    letI := typeACoveredCompactChartedSpace CL hpL
    letI := typeACoveredCompactLieGroup CL hpL
    letI := typeACoveredCompactChartedSpace CR hpR
    letI := typeACoveredCompactLieGroup CR hpR
    ∀ (hρ : IsSmoothFiniteRepresentation (I := Iₗ) inferInstance ρ)
      (hσ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance σ)
      (hπ : IsSmoothFiniteRepresentation (I := (Iₗ).prod Iᵣ) inferInstance
        (Representation.tprod (ρ.comp (MonoidHom.fst L R)) (σ.comp (MonoidHom.snd L R)))),
      (∀ z, (imaginaryFiniteRepresentationDifferential inferInstance _ hπ
        (rootCompactGenerator (I := (Iₗ).prod Iᵣ)
          (fun t : ℝ ↦ (typeACoveredCompactPlaneRotation CL hpL eL (2 * t), (1 : R)))
          (by simp))).HasEigenvalue z → ‖z‖ ≤ 1 / 2) →
      (∀ (eR : Uᵣ) (d : ℝ), d = 1 ∨ d = -1 →
        let ξ : ℝ → L × R := fun t ↦
          (typeACoveredCompactPlaneRotation CL hpL eL t,
            typeACoveredCompactPlaneRotation CR hpR eR (d * t))
        let hξ : ξ 0 = 1 := by simp [ξ]
        ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance _ hπ
          (rootCompactGenerator ξ hξ)).HasEigenvalue z → ‖z‖ ≤ 1 / 2) →
      ρ = 1 ∧ HasRepresentationLevelAtMost (I := Iᵣ) inferInstance σ hσ
        (fun eR : Uᵣ ↦ rootCompactGenerator (I := Iᵣ)
          (typeACoveredCompactPlaneRotation CR hpR eR)
          (typeACoveredCompactPlaneRotation_zero CR hpR eR)) (1 / 2) := by
  classical
  letI := typeACoveredCompactChartedSpace CL hpL
  letI := typeACoveredCompactLieGroup CL hpL
  letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  intro hρ hσ hπ hshort hlong
  let γ : ℝ → L := typeACoveredCompactPlaneRotation CL hpL eL
  have hγ : ContMDiff 𝓘(ℝ, ℝ) Iₗ ∞ γ :=
    contMDiff_typeACoveredCompactPlaneRotation CL hpL eL
  have hγ0 : γ 0 = 1 := typeACoveredCompactPlaneRotation_zero CL hpL eL
  have hγadd := typeACoveredCompactPlaneRotation_add CL hpL eL
  have hperiod : ρ (γ (2 * Real.pi)) = 1 := by
    have hp : CL.proj (γ (2 * Real.pi)) = 1 := by
      change CL.proj (typeACoveredCompactPlaneRotation CL hpL eL (2 * Real.pi)) = 1
      rw [typeACoveredCompactPlaneRotation_proj, typeACompactPlaneRotation_two_pi]
    rcases (CL.kernel_iff _).mp hp with he | he
    · rw [he, map_one]
    · rw [he, hzL]
  letI : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[L] ρ.asModule
  letI : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  letI : Nontrivial σ.asModule := IsSimpleModule.nontrivial ℂ[R] σ.asModule
  letI : Nontrivial W := σ.asModuleEquiv.symm.toEquiv.nontrivial
  let A := imaginaryFiniteRepresentationDifferential inferInstance ρ hρ
    (rootCompactGenerator (I := Iₗ) γ hγ0)
  have hsmall (z : ℂ) (hz : A.HasEigenvalue z) : ‖z‖ ≤ 1 / 4 := by
    let η : ℝ → R := fun _ ↦ 1
    have hη0 : η 0 = 1 := rfl
    obtain ⟨b, hb⟩ := (imaginaryFiniteRepresentationDifferential inferInstance σ hσ
      (rootCompactGenerator (I := Iᵣ) η hη0)).exists_eigenvalue
    have hh := externalTensor_hasEigenvalue_scaled_rotations ρ σ hρ hσ hπ γ η hγ
      contMDiff_const hγ0 hη0 hγadd (by intros; simp [η]) 2 0 hz hb
    have hbound : ‖(2 : ℂ) * z‖ ≤ 1 / 2 := hshort _ (by
      simpa only [η, Complex.ofReal_ofNat, Complex.ofReal_zero, zero_mul, add_zero] using hh)
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at hbound
    linarith
  have hzero (z : ℂ) (hz : A.HasEigenvalue z) : z = 0 := by
    obtain ⟨a, rfl⟩ := two_pi_action_period_imaginary_eigenvalue ρ hρ
      γ hγ hγ0 hγadd hperiod z hz
    by_cases ha : a = 0
    · simp [ha]
    · have hpos : 0 < |a| := abs_pos.mpr ha
      have hone : 1 ≤ |a| := by omega
      have hnorm : 1 ≤ ‖(a : ℂ)‖ := by
        rw [Complex.norm_intCast]
        exact_mod_cast hone
      have hs := hsmall (a : ℂ) hz
      linarith
  have hlevel0 : HasRepresentationLevelAtMost (I := Iₗ) inferInstance ρ hρ
      (fun _ : Unit ↦ rootCompactGenerator (I := Iₗ) γ hγ0) 0 := by
    refine ⟨le_rfl, fun _ z hz ↦ ?_⟩
    rw [hzero z hz, norm_zero]
  obtain ⟨k, hk, _⟩ := exists_typeBLeftFactor_row CL hpL inferInstance ρ hzL eL 0
    (by norm_num) hρ (by simpa only [Int.cast_zero, γ] using hlevel0)
  have htrivial : ρ = 1 := (hk rfl).2
  obtain ⟨a, ha⟩ := A.exists_eigenvalue
  have ha0 : A.HasEigenvalue 0 := hzero a ha ▸ ha
  refine ⟨htrivial, by norm_num, fun eR z hz ↦ ?_⟩
  have hh := externalTensor_hasEigenvalue_scaled_rotations ρ σ hρ hσ hπ γ
    (typeACoveredCompactPlaneRotation CR hpR eR) hγ
    (contMDiff_typeACoveredCompactPlaneRotation CR hpR eR) hγ0
    (typeACoveredCompactPlaneRotation_zero CR hpR eR) hγadd
    (typeACoveredCompactPlaneRotation_add CR hpR eR) 1 1 ha0 hz
  exact hlong eR 1 (Or.inl rfl) z (by
    simpa only [Complex.ofReal_one, one_mul, mul_zero, zero_add] using hh)

end Langlands.RealCoveringGroups
