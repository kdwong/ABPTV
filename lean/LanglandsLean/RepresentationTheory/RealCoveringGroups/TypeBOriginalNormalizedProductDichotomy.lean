import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalReferenceBounds
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBLeftExteriorEmbedding
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBLeftExteriorConstituents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBMixedIntegralRotationBounds
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBGenuinePlanePeriod
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBProductCentralScalars
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalProjectedRootRotations

/-! The factor dichotomy for the original normalized type B root family. -/

noncomputable section

namespace Langlands.RealCoveringGroups

section
open Matrix RealCoveringGroup Representation
open scoped ContDiff Manifold Matrix.Norms.Operator
open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing
variable {n : ℕ} {L V : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
local notation "J" => Fin (n + 1)
local notation "P" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥S)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- The irreducible left factor is the pullback of an exterior type,
with exactly the two possible Hodge constituents in middle degree. -/
theorem exists_typeBLeftFactor_row
    (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
    (hp : IsCoveringMap (C.proj : L → SO))
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ L V) [IsIrreducible ρ]
    (hz : ρ C.z = 1) (e : P) (b : ℤ) (hb : b ≤ 1) :
    letI : ChartedSpace ↥S L := typeACoveredCompactChartedSpace C hp
    letI : LieGroup Iₒ ∞ L := typeACoveredCompactLieGroup C hp
    ∀ (hρ : IsSmoothFiniteRepresentation (I := Iₒ) hV ρ),
      HasRepresentationLevelAtMost hV ρ hρ
        (fun _ : Unit ↦ rootCompactGenerator (I := Iₒ) (typeACoveredCompactPlaneRotation C hp e)
          (typeACoveredCompactPlaneRotation_zero C hp e)) (b : ℝ) →
      ∃ k : ℕ, (b = 0 → k = 0 ∧ ρ = 1) ∧
        ((2*k < Fintype.card J ∧
          Nonempty (ρ.Equiv ((compactExteriorPowerRepresentation (ι := J) k).comp C.proj))) ∨
        ∃ (hk : 2*k = Fintype.card J) (u : ℂ), u*u = (-1 : ℂ)^k ∧
          Nonempty (ρ.Equiv (((compactMiddleExteriorEigenspace («J» := J) k hk u).toRepresentation).comp
            C.proj))) := by
  letI : ChartedSpace ↥S L := typeACoveredCompactChartedSpace C hp
  letI : LieGroup Iₒ ∞ L := typeACoveredCompactLieGroup C hp
  intro hρ hlevel
  obtain ⟨σ, hi, he, k, hk, f, hf, hzero⟩ :=
    exists_typeBLeftFactor_exteriorEmbedding C hp hV ρ hz e b hb hρ hlevel
  letI := hi
  have hktwo : 2*k ≤ Fintype.card J := by rw [Fintype.card_fin]; omega
  refine ⟨k, hzero, ?_⟩
  subst ρ
  have pullback {Y : Type} [AddCommMonoid Y] [Module ℂ Y] {τ : Representation ℂ SO Y}
      (d : σ.Equiv τ) : Representation.Equiv (σ.comp C.proj) (τ.comp C.proj) :=
    Representation.Equiv.mk d.toLinearEquiv
      (fun g ↦ d.toIntertwiningMap.isIntertwining' (C.proj g))
  rcases orthogonalExteriorEmbedding_eq_row k hktwo σ f hf with ⟨hn, ⟨d⟩⟩ | ⟨hn, u, hu, ⟨d⟩⟩
  · exact Or.inl ⟨hn, ⟨pullback d⟩⟩
  · exact Or.inr ⟨hn, u, hu, ⟨pullback
      (τ := (compactMiddleExteriorEigenspace («J» := J) k hn u).toRepresentation) d⟩⟩
end

section
open Matrix Module Representation RealCoveringGroup
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold TensorProduct MonoidAlgebra Matrix.Norms.Operator
set_option quotPrecheck false
set_option Elab.async false

attribute [local instance] complexModuleReal complexModuleScalarTower

section PeriodicProduct

variable {E F X Y K L V W ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Y]
  {I : ModelWithCorners ℝ E X} {J : ModelWithCorners ℝ F Y}
  [Group K] [TopologicalSpace K] [ChartedSpace X K]
  [Group L] [TopologicalSpace L] [ChartedSpace Y L]
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]

/-- An actual represented period of two pi gives integral imaginary eigenvalues,
including when the unrepresented lift has period four pi. -/
theorem two_pi_action_period_imaginary_eigenvalue
    (ρ : Representation ℂ K V) (hρ : IsSmoothFiniteRepresentation (I := I) inferInstance ρ)
    (γ : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hmul : ∀ s t, γ (s + t) = γ s * γ t)
    (hp : ρ (γ (2 * Real.pi)) = 1) (z : ℂ)
    (hz : (imaginaryFiniteRepresentationDifferential inferInstance ρ hρ
      (rootCompactGenerator (I := I) γ h0)).HasEigenvalue z) :
    ∃ a : ℤ, z = (a : ℂ) := by
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have he := hv.apply_eq_smul
  simp only [imaginaryFiniteRepresentationDifferential_apply] at he
  have hd : finiteOrbitDerivative inferInstance ρ v (rootCompactGenerator (I := I) γ h0) =
      (-Complex.I * z) • v := by
    calc
      _ = (-Complex.I) • (Complex.I • finiteOrbitDerivative inferInstance ρ v
          (rootCompactGenerator (I := I) γ h0)) := by simp [smul_smul]
      _ = (-Complex.I) • (z • v) := congrArg (fun w ↦ (-Complex.I) • w) he
      _ = _ := by rw [smul_smul]
  have ht := oneParameter_apply_of_eigenvector inferInstance ρ hρ γ hs h0 hmul
    v (-Complex.I * z) hd (2 * Real.pi)
  rw [hp, Module.End.one_apply] at ht
  have hexp : Complex.exp ((-Complex.I * z) * (↑(2 * Real.pi) : ℂ)) = 1 :=
    smul_left_injective ℂ hv.2 (by simpa only [one_smul] using ht.symm)
  obtain ⟨a, ha⟩ := Complex.exp_eq_one_iff.mp hexp
  refine ⟨-a, ?_⟩
  have hfactor : -Complex.I * (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  apply mul_left_cancel₀ hfactor
  calc
    (-Complex.I * (2 * (Real.pi : ℂ))) * z =
        (-Complex.I * z) * (↑(2 * Real.pi) : ℂ) := by push_cast; ring
    _ = (a : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := ha
    _ = (-Complex.I * (2 * (Real.pi : ℂ))) * ((-a : ℤ) : ℂ) := by push_cast; ring

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero integral left weight with unit bound forces the genuine right
spectrum to have plane level at most one half. -/
theorem externalTensor_half_right_bound_of_nonzero_integral_left
    (ρ : Representation ℂ K V) (σ : Representation ℂ L W)
    (hρ : IsSmoothFiniteRepresentation (I := I) inferInstance ρ)
    (hσ : IsSmoothFiniteRepresentation (I := J) inferInstance σ)
    (hπ : IsSmoothFiniteRepresentation (I := I.prod J) inferInstance
      (Representation.tprod (ρ.comp (MonoidHom.fst K L)) (σ.comp (MonoidHom.snd K L))))
    (γ : ℝ → K) (η : ι → ℝ → L)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hη : ∀ i, ContMDiff 𝓘(ℝ, ℝ) J ∞ (η i))
    (hγ0 : γ 0 = 1) (hη0 : ∀ i, η i 0 = 1)
    (hγmul : ∀ s t, γ (s + t) = γ s * γ t)
    (hηmul : ∀ i s t, η i (s + t) = η i s * η i t)
    (hp : ρ (γ (2 * Real.pi)) = 1)
    (hperiod : ∀ i, η i (4 * Real.pi) = 1)
    (hg : ∀ i, σ (η i (2 * Real.pi)) = -1)
    (hshort : ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance ρ hρ
      (rootCompactGenerator γ hγ0)).HasEigenvalue z → ‖z‖ ≤ 1)
    (hlong : ∀ i (d : ℝ), d = 1 ∨ d = -1 →
      let ξ : ℝ → K × L := fun t ↦ (γ t, η i (d * t))
      let hξ : ξ 0 = 1 := Prod.ext hγ0 (by simp [ξ, hη0])
      ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance _ hπ
        (rootCompactGenerator ξ hξ)).HasEigenvalue z → ‖z‖ ≤ 2)
    (hnonzero : ∃ z, (imaginaryFiniteRepresentationDifferential inferInstance ρ hρ
      (rootCompactGenerator γ hγ0)).HasEigenvalue z ∧ z ≠ 0) :
    HasRepresentationLevelAtMost (I := J) inferInstance σ hσ
      (fun i ↦ rootCompactGenerator (I := J) (η i) (hη0 i)) (1 / 2) := by
  obtain ⟨a0, ha0, ha0ne⟩ := hnonzero
  obtain ⟨a, ha⟩ := two_pi_action_period_imaginary_eigenvalue ρ hρ γ hγ hγ0 hγmul hp a0 ha0
  have hane : a ≠ 0 := by intro he; simp [he] at ha; exact ha0ne ha
  have haint : |a| ≤ 1 := by
    have hn := hshort a0 ha0
    rw [ha, Complex.norm_intCast] at hn
    exact_mod_cast hn
  have hadouble : |2 * a| ≤ 2 := by rw [abs_mul]; norm_num; omega
  have heven : Even (2 * a) := ⟨a, by ring⟩
  have hae : (imaginaryFiniteRepresentationDifferential inferInstance ρ hρ
      (rootCompactGenerator γ hγ0)).HasEigenvalue (((2 * a : ℤ) : ℂ) / 2) := by
    have hcast : (((2 * a : ℤ) : ℂ) / 2) = (a : ℂ) := by push_cast; ring
    rw [hcast, ← ha]
    exact ha0
  refine ⟨by norm_num, fun i z hz ↦ ?_⟩
  obtain ⟨b, hbodd, hb⟩ := genuine_four_pi_period_imaginary_eigenvalue inferInstance σ hσ
    (η i) (hη i) (hη0 i) (hηmul i) (hperiod i) (hg i) z hz
  have hbe : (imaginaryFiniteRepresentationDifferential inferInstance σ hσ
      (rootCompactGenerator (η i) (hη0 i))).HasEigenvalue ((b : ℂ) / 2) := hb ▸ hz
  have hsum := externalTensor_absDoubledWeights_le_four_of_long_rotations
    ρ σ hρ hσ hπ γ (η i) hγ (hη i) hγ0 (hη0 i) hγmul (hηmul i) (hlong i) hae hbe
  have habs : |b| = 1 := by
    rcases typeB_mixed_integral_doubled_weight_cases (2 * a) b heven hbodd hadouble hsum with h | h
    · exact False.elim (hane (by omega))
    · exact h.2
  have hreal : |(b : ℝ)| = 1 := by exact_mod_cast habs
  have hnorm : ‖z‖ = 1 / 2 := by
    rw [hb, norm_div, Complex.norm_intCast, Complex.norm_ofNat, hreal]
  exact hnorm.le

set_option backward.isDefEq.respectTransparency false in
/-- A zero left weight leaves a genuine right factor of plane level at most three halves. -/
theorem externalTensor_three_halves_right_bound_of_zero_left
    (ρ : Representation ℂ K V) (σ : Representation ℂ L W)
    (hρ : IsSmoothFiniteRepresentation (I := I) inferInstance ρ)
    (hσ : IsSmoothFiniteRepresentation (I := J) inferInstance σ)
    (hπ : IsSmoothFiniteRepresentation (I := I.prod J) inferInstance
      (Representation.tprod (ρ.comp (MonoidHom.fst K L)) (σ.comp (MonoidHom.snd K L))))
    (γ : ℝ → K) (η : ι → ℝ → L)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hη : ∀ i, ContMDiff 𝓘(ℝ, ℝ) J ∞ (η i))
    (hγ0 : γ 0 = 1) (hη0 : ∀ i, η i 0 = 1)
    (hγmul : ∀ s t, γ (s + t) = γ s * γ t)
    (hηmul : ∀ i s t, η i (s + t) = η i s * η i t)
    (hperiod : ∀ i, η i (4 * Real.pi) = 1)
    (hg : ∀ i, σ (η i (2 * Real.pi)) = -1)
    (hlong : ∀ i (d : ℝ), d = 1 ∨ d = -1 →
      let ξ : ℝ → K × L := fun t ↦ (γ t, η i (d * t))
      let hξ : ξ 0 = 1 := Prod.ext hγ0 (by simp [ξ, hη0])
      ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance _ hπ
        (rootCompactGenerator ξ hξ)).HasEigenvalue z → ‖z‖ ≤ 2)
    (hzero : (imaginaryFiniteRepresentationDifferential inferInstance ρ hρ
      (rootCompactGenerator γ hγ0)).HasEigenvalue 0) :
    HasRepresentationLevelAtMost (I := J) inferInstance σ hσ
      (fun i ↦ rootCompactGenerator (I := J) (η i) (hη0 i)) (3 / 2) := by
  refine ⟨by norm_num, fun i z hz ↦ ?_⟩
  have hbound (b : ℂ) (hb : (imaginaryFiniteRepresentationDifferential inferInstance σ hσ
      (rootCompactGenerator (η i) (hη0 i))).HasEigenvalue b) : ‖b‖ ≤ 2 := by
    apply hlong i 1 (Or.inl rfl)
    have he := externalTensor_hasEigenvalue_scaled_rotations ρ σ hρ hσ hπ γ (η i)
      hγ (hη i) hγ0 (hη0 i) hγmul (hηmul i) 1 1 hzero hb
    simpa only [Complex.ofReal_one, one_mul, mul_zero, zero_add] using he
  exact genuine_rotation_spectral_bound_three_halves inferInstance σ hσ (η i) (hη i)
    (hη0 i) (hηmul i) (hperiod i) (hg i) hbound z hz

end PeriodicProduct

section CoveredProduct

open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing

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

variable
  [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 2)) ℝ) L)
  (hCL : IsCoveringMap (CL.proj : L → Matrix.specialOrthogonalGroup (Fin (n + 2)) ℝ))
  (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
  (hCR : IsCoveringMap (CR.proj : R → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
  (ER : R ≃ₜ* spinGroup
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))
  (hzER : (ER CR.z : CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))) = -1)
  (hxER : ∀ r, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ
      (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (ER r) : Module.End ℝ (Fin (n + 1) → ℝ)))

include hzER hxER in
/-- The actual doubled short rotation and both long orientations force the
trivial-left or half-level-right alternative on the covering compact product. -/
theorem typeBCoveredProduct_petite_factor_dichotomy
    (ρ : Representation ℂ L V) (σ : Representation ℂ R W)
    [IsIrreducible ρ] [IsIrreducible σ]
    (hzL : ρ CL.z = 1) (hgR : CR.IsGenuine σ) (eL : Uₗ) :
    letI := typeACoveredCompactChartedSpace CL hCL
    letI := typeACoveredCompactLieGroup CL hCL
    letI := typeACoveredCompactChartedSpace CR hCR
    letI := typeACoveredCompactLieGroup CR hCR
    ∀ (hρ : IsSmoothFiniteRepresentation (I := Iₗ) inferInstance ρ)
      (hσ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance σ)
      (hπ : IsSmoothFiniteRepresentation (I := (Iₗ).prod Iᵣ) inferInstance
        (Representation.tprod (ρ.comp (MonoidHom.fst L R)) (σ.comp (MonoidHom.snd L R)))),
      (∀ z, (imaginaryFiniteRepresentationDifferential inferInstance _ hπ
        (rootCompactGenerator (I := (Iₗ).prod Iᵣ)
          (fun t : ℝ ↦ (typeACoveredCompactPlaneRotation CL hCL eL (2 * t), (1 : R)))
          (Prod.ext (by simpa using typeACoveredCompactPlaneRotation_zero CL hCL eL) rfl))).HasEigenvalue z →
        ‖z‖ ≤ 2) →
      (∀ (eR : Uᵣ) (d : ℝ), d = 1 ∨ d = -1 →
        let ξ : ℝ → L × R := fun t ↦
          (typeACoveredCompactPlaneRotation CL hCL eL t,
            typeACoveredCompactPlaneRotation CR hCR eR (d * t))
        let hξ : ξ 0 = 1 := Prod.ext (typeACoveredCompactPlaneRotation_zero CL hCL eL)
          (by simp [ξ, typeACoveredCompactPlaneRotation_zero CR hCR eR])
        ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance _ hπ
          (rootCompactGenerator ξ hξ)).HasEigenvalue z → ‖z‖ ≤ 2) →
      HasRepresentationLevelAtMost (I := Iₗ) inferInstance ρ hρ
        (fun _ : Unit ↦ rootCompactGenerator (I := Iₗ)
          (typeACoveredCompactPlaneRotation CL hCL eL)
          (typeACoveredCompactPlaneRotation_zero CL hCL eL)) 1 ∧
      ((ρ = 1 ∧ HasRepresentationLevelAtMost (I := Iᵣ) inferInstance σ hσ
        (fun eR : Uᵣ ↦ rootCompactGenerator (I := Iᵣ)
          (typeACoveredCompactPlaneRotation CR hCR eR)
          (typeACoveredCompactPlaneRotation_zero CR hCR eR)) (3 / 2)) ∨
       HasRepresentationLevelAtMost (I := Iᵣ) inferInstance σ hσ
        (fun eR : Uᵣ ↦ rootCompactGenerator (I := Iᵣ)
          (typeACoveredCompactPlaneRotation CR hCR eR)
          (typeACoveredCompactPlaneRotation_zero CR hCR eR)) (1 / 2)) := by
  classical
  letI := typeACoveredCompactChartedSpace CL hCL
  letI := typeACoveredCompactLieGroup CL hCL
  letI := typeACoveredCompactChartedSpace CR hCR
  letI := typeACoveredCompactLieGroup CR hCR
  intro hρ hσ hπ hshort hlong
  let γ : ℝ → L := typeACoveredCompactPlaneRotation CL hCL eL
  let η : Uᵣ → ℝ → R := fun e t ↦ typeACoveredCompactPlaneRotation CR hCR e t
  have hγ0 : γ 0 = 1 := typeACoveredCompactPlaneRotation_zero CL hCL eL
  have hη0 : ∀ e, η e 0 = 1 := typeACoveredCompactPlaneRotation_zero CR hCR
  have hγ : ContMDiff 𝓘(ℝ, ℝ) Iₗ ∞ γ :=
    contMDiff_typeACoveredCompactPlaneRotation CL hCL eL
  have hη : ∀ e, ContMDiff 𝓘(ℝ, ℝ) Iᵣ ∞ (η e) :=
    contMDiff_typeACoveredCompactPlaneRotation CR hCR
  have hγmul := typeACoveredCompactPlaneRotation_add CL hCL eL
  have hηmul := typeACoveredCompactPlaneRotation_add CR hCR
  have hηp := typeACoveredCompactPlaneRotation_four_pi CR hCR
  have hηg (e : Uᵣ) : σ (η e (2 * Real.pi)) = -1 :=
    genuine_typeBCoveredCompactPlaneRotation_two_pi CR hCR ER hzER hxER σ hgR e
  have hγp : ρ (γ (2 * Real.pi)) = 1 := by
    have hproj : CL.proj (γ (2 * Real.pi)) = 1 := by
      change CL.proj (typeACoveredCompactPlaneRotation CL hCL eL (2 * Real.pi)) = 1
      rw [typeACoveredCompactPlaneRotation_proj, typeACompactPlaneRotation_two_pi]
    rcases (CL.kernel_iff _).mp hproj with he | he
    · rw [he, map_one]
    · rw [he, hzL]
  letI : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[L] ρ.asModule
  letI : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  letI : Nontrivial σ.asModule := IsSimpleModule.nontrivial ℂ[R] σ.asModule
  letI : Nontrivial W := σ.asModuleEquiv.symm.toEquiv.nontrivial
  have hleft : HasRepresentationLevelAtMost (I := Iₗ) inferInstance ρ hρ
      (fun _ : Unit ↦ rootCompactGenerator (I := Iₗ) γ hγ0) 1 :=
    ⟨by norm_num, fun _ z hz ↦ externalTensor_leftWeights_le_one_of_doubled_rotation
      ρ σ hρ hσ hπ γ hγ hγ0 hγmul hshort z hz⟩
  refine ⟨hleft, ?_⟩
  let A := imaginaryFiniteRepresentationDifferential inferInstance ρ hρ
    (rootCompactGenerator (I := Iₗ) γ hγ0)
  by_cases hzero : ∀ z, A.HasEigenvalue z → z = 0
  · have hlevel0 : HasRepresentationLevelAtMost (I := Iₗ) inferInstance ρ hρ
        (fun _ : Unit ↦ rootCompactGenerator (I := Iₗ) γ hγ0) 0 := by
      refine ⟨le_rfl, fun _ z hz ↦ ?_⟩
      rw [hzero z hz, norm_zero]
    obtain ⟨k, hk, _⟩ := exists_typeBLeftFactor_row CL hCL inferInstance ρ hzL eL 0
      (by norm_num) hρ (by simpa only [Int.cast_zero, γ] using hlevel0)
    have htrivial : ρ = 1 := (hk rfl).2
    obtain ⟨a, ha⟩ := A.exists_eigenvalue
    have ha0 : A.HasEigenvalue 0 := hzero a ha ▸ ha
    refine Or.inl ⟨htrivial, ?_⟩
    exact externalTensor_three_halves_right_bound_of_zero_left ρ σ hρ hσ hπ
      γ η hγ hη hγ0 hη0 hγmul hηmul hηp hηg hlong ha0
  · have hn : ∃ z, A.HasEigenvalue z ∧ z ≠ 0 := by
      push_neg at hzero
      exact hzero
    exact Or.inr (externalTensor_half_right_bound_of_nonzero_integral_left ρ σ hρ hσ hπ
      γ η hγ hη hγ0 hη0 hγmul hηmul hγp hηp hηg (hleft.2 ()) hlong hn)

end CoveredProduct
end

section
open Matrix Module Representation RealCoveringGroup
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold TensorProduct Matrix.Norms.Operator
set_option quotPrecheck false
set_option Elab.async false
attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

attribute [local instance] complexModuleReal complexModuleScalarTower

variable {n : ℕ} {L R V W Z H B D A : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
  [AddCommGroup Z] [Module ℂ Z] [Group H]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]

local notation "J₀" => Unit ⊕ Fin (n + 1)
local notation "Jₗ" => Fin (n + 2)
local notation "Jᵣ" => Fin (n + 1)
local notation "Uₗ" => (Fin 2 ⊕ Fin (Fintype.card Jₗ - 2)) ≃ Jₗ
local notation "Uᵣ" => (Fin 2 ⊕ Fin (Fintype.card Jᵣ - 2)) ≃ Jᵣ
local notation "Sₗ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Jₗ ℝ)
local notation "Sᵣ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Jᵣ ℝ)
local notation "Iₗ" => 𝓘(ℝ, ↥Sₗ)
local notation "Iᵣ" => 𝓘(ℝ, ↥Sᵣ)

variable
  [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]

set_option backward.isDefEq.respectTransparency false in
/-- Genuine Cartan occurrence and the petite bounds on the original root
family force the two compact-factor alternatives. The plane bounds and
the factor scalars are conclusions, not additional assumptions. -/
theorem typeBOriginalProduct_petite_factor_dichotomy
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ Fin (n + 1)) ℝ) L)
    (hpL : IsCoveringMap
      (CL.proj : L → Matrix.specialOrthogonalGroup (Unit ⊕ Fin (n + 1)) ℝ))
    (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
    (hpR : IsCoveringMap (CR.proj : R → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
    (ER : R ≃ₜ* spinGroup
      (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))
    (hzER : (ER CR.z : CliffordAlgebra
      (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))) = -1)
    (hxER : ∀ r, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction (QuadraticMap.weightedSumSquares ℝ
        (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (ER r) : Module.End ℝ (Fin (n + 1) → ℝ)))
    (ρ : Representation ℂ L V) (σ : Representation ℂ R W)
    [IsIrreducible ρ] [IsIrreducible σ]
    (δ : Representation ℂ H Z) (i : H →* L × R) (m : H)
    (hm : i m = (CL.z, 1)) (hδ : δ m = 1)
    (f : IntertwiningMap
      ((Representation.tprod (ρ.comp (MonoidHom.fst L R))
        (σ.comp (MonoidHom.snd L R))).comp i) δ) (hf : f ≠ 0)
    (hg : (Representation.tprod (ρ.comp (MonoidHom.fst L R))
      (σ.comp (MonoidHom.snd L R))) (CL.z, CR.z) = -1)
    (γ : A → ℝ → L × R) (hγ0 : ∀ a, γ a 0 = 1)
    (eL eS : (Fin 2 ⊕ B) ≃ J₀) (eR : (Fin 2 ⊕ D) ≃ Jᵣ)
    (hprojLong : ∀ (d : ℝ), d = 1 ∨ d = -1 → ∃ a,
      (∀ t, (CL.proj (γ a t).1, CR.proj (γ a t).2) =
        orthogonalPairedPlaneRotation eL eR d t) ∨
      (∀ t, (CL.proj (γ a t).1, CR.proj (γ a t).2) =
        orthogonalPairedPlaneRotation eL eR d (-t)))
    (hprojShort : ∃ a,
      (∀ t, (CL.proj (γ a t).1, CR.proj (γ a t).2) =
        orthogonalDoubledPlaneRotation (Q := Jᵣ) eS t) ∨
      (∀ t, (CL.proj (γ a t).1, CR.proj (γ a t).2) =
        orthogonalDoubledPlaneRotation (Q := Jᵣ) eS (-t))) :
    let CL' := typeBPositiveCoordinateCover CL
    let hpL' := typeBPositiveCoordinateCover_isCoveringMap CL hpL
    let π := Representation.tprod (ρ.comp (MonoidHom.fst L R)) (σ.comp (MonoidHom.snd L R))
    letI := typeACoveredCompactChartedSpace CL' hpL'
    letI := typeACoveredCompactLieGroup CL' hpL'
    letI := typeACoveredCompactChartedSpace CR hpR
    letI := typeACoveredCompactLieGroup CR hpR
    ∀ (hρ : IsSmoothFiniteRepresentation (I := Iₗ) inferInstance ρ)
      (hσ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance σ)
      (hπ : IsSmoothFiniteRepresentation (I := (Iₗ).prod Iᵣ) inferInstance π)
      (hγ : ∀ a, ContMDiff 𝓘(ℝ, ℝ) ((Iₗ).prod Iᵣ) ∞ (γ a)),
      (∀ a z, (imaginaryFiniteRepresentationDifferential inferInstance π hπ
        (rootCompactGenerator (γ a) (hγ0 a))).HasEigenvalue z → ‖z‖ ≤ 2) →
      ρ CL.z = 1 ∧ CR.IsGenuine σ ∧
      ∃ fS : Uₗ,
        HasRepresentationLevelAtMost (I := Iₗ) inferInstance ρ hρ
          (fun _ : Unit ↦ rootCompactGenerator (I := Iₗ)
            (typeACoveredCompactPlaneRotation CL' hpL' fS)
            (typeACoveredCompactPlaneRotation_zero CL' hpL' fS)) 1 ∧
        ((ρ = 1 ∧ HasRepresentationLevelAtMost (I := Iᵣ) inferInstance σ hσ
          (fun fR : Uᵣ ↦ rootCompactGenerator (I := Iᵣ)
            (typeACoveredCompactPlaneRotation CR hpR fR)
            (typeACoveredCompactPlaneRotation_zero CR hpR fR)) (3 / 2)) ∨
         HasRepresentationLevelAtMost (I := Iᵣ) inferInstance σ hσ
          (fun fR : Uᵣ ↦ rootCompactGenerator (I := Iᵣ)
            (typeACoveredCompactPlaneRotation CR hpR fR)
            (typeACoveredCompactPlaneRotation_zero CR hpR fR)) (1 / 2)) := by
  intro CL' hpL' π
  letI := typeACoveredCompactChartedSpace CL' hpL'
  letI := typeACoveredCompactLieGroup CL' hpL'
  letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  intro hρ hσ hπ hγ hbound
  obtain ⟨hzL, hgR⟩ := typeBCoveredProduct_factor_scalars_of_cartan_occurrence
    CL CR ρ σ δ i m hm hδ f hf hg
  obtain ⟨fS, hshort, hlong⟩ := typeBOriginalProduct_plane_bounds_of_reference_root_curves
    CL hpL CR hpR inferInstance π γ hγ0 eL eS eR hprojLong hprojShort 2 hπ hγ hbound
  refine ⟨hzL, hgR, fS, ?_⟩
  exact typeBCoveredProduct_petite_factor_dichotomy CL' hpL' CR hpR ER hzER hxER
    ρ σ hzL hgR fS hρ hσ hπ hshort (hlong fS)
end
open Matrix Module Representation RealCoveringGroup LieAlgebra LieAlgebra.Orthogonal LieModule
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold TensorProduct Matrix.Norms.Operator
set_option quotPrecheck false
set_option Elab.async false
attribute [local instance] LieRing.ofAssociativeRing
  isCartanSubalgebra_typeBDiagonalCartan isTriangularizable_typeBDiagonalCartan
open scoped SpecialOrthogonalCayley

attribute [local instance] complexModuleReal complexModuleScalarTower
variable {n : ℕ} {L R V W Z H G E X : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [CompactSpace L] [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [CompactSpace R]
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ
  W] [AddCommGroup Z] [Module ℂ Z] [Group H] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace
  E] [FiniteDimensional ℝ E] [TopologicalSpace X] {IG : ModelWithCorners ℝ E X} [Group G]
  [TopologicalSpace G] [ChartedSpace X G] [LieGroup IG ∞ G] [BoundarylessManifold IG G] [T2Space G]
local notation "J₀" => Unit ⊕ Fin (n + 1)
local notation "Jₗ" => Fin (n + 2)
local notation "Jᵣ" => Fin (n + 1)
local notation "Uₗ" => (Fin 2 ⊕ Fin (Fintype.card Jₗ - 2)) ≃ Jₗ
local notation "Uᵣ" => (Fin 2 ⊕ Fin (Fintype.card Jᵣ - 2)) ≃ Jᵣ
local notation "Sₗ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Jₗ ℝ)
local notation "Sᵣ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Jᵣ ℝ)
local notation "Iₗ" => 𝓘(ℝ, ↥Sₗ)
local notation "Iᵣ" => 𝓘(ℝ, ↥Sᵣ)
local notation "𝔤" => GroupLieAlgebra IG G
local notation "M₀" => Matrix (J₀ ⊕ Jᵣ) (J₀ ⊕ Jᵣ) ℝ

attribute [local instance] finiteDimensionalGroupLieAlgebra
local instance (priority := 2000) normalizedDichotomyMatrixTopology : TopologicalSpace M₀ :=
  let N : NormedAddCommGroup M₀ := inferInstance
  N.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
local instance normalizedDichotomyMatrixComplete : CompleteSpace M₀ :=
  FiniteDimensional.complete ℝ _
variable [TopologicalSpace (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n +
  1)) ↦ (-1 : ℝ))))] [IsModuleTopology ℝ (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _
  : (Fin (n + 1)) ↦ (-1 : ℝ))))]
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The normalized original root family itself supplies the reference curves.
Thus the petite factor dichotomy follows from the original root-level bound
and Cartan occurrence, without any additional plane-bound hypotheses. -/
theorem typeBOriginalProduct_petite_factor_dichotomy_of_normalized_roots
    (hn : 1 ≤ n) [IsKilling ℝ 𝔤] [IsKilling ℝ (typeB Jᵣ ℝ)]
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (J₀) ℝ) L)
    (hpL : IsCoveringMap (CL.proj : L → Matrix.specialOrthogonalGroup (J₀) ℝ))
    (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Jᵣ) ℝ) R)
    (hpR : IsCoveringMap (CR.proj : R → Matrix.specialOrthogonalGroup (Jᵣ) ℝ))
    (ER : R ≃ₜ* spinGroup (QuadraticMap.weightedSumSquares ℝ (fun _ : Jᵣ ↦ (-1 : ℝ))))
    (hzER : (ER CR.z : CliffordAlgebra
      (QuadraticMap.weightedSumSquares ℝ (fun _ : Jᵣ ↦ (-1 : ℝ)))) = -1)
    (hxER : ∀ r, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction (QuadraticMap.weightedSumSquares ℝ
        (fun _ : Jᵣ ↦ (-1 : ℝ))) (ER r) : Module.End ℝ (Jᵣ → ℝ)))
    (ρ : Representation ℂ L V) (σ : Representation ℂ R W) [IsIrreducible ρ] [IsIrreducible σ]
    (δ : Representation ℂ H Z) (i : H →* L × R) (m : H) (hm : i m = (CL.z, 1)) (hδ : δ m = 1)
    (f : IntertwiningMap ((Representation.tprod (ρ.comp (MonoidHom.fst L R))
        (σ.comp (MonoidHom.snd L R))).comp i) δ) (hf : f ≠ 0)
    (hg : (Representation.tprod (ρ.comp (MonoidHom.fst L R))
      (σ.comp (MonoidHom.snd L R))) (CL.z, CR.z) = -1)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ X : a, mulAutDifferential θ hθ hθi (X : 𝔤) = -(X : 𝔤)) (D₀ : 𝔤 ≃ₗ⁅ℝ⁆ so' J₀ Jᵣ ℝ)
    (hDθ : ∀ X, (D₀ (mulAutDifferential θ hθ hθi X) : M₀) = -(D₀ X : M₀)ᵀ) (x : a ≃ₗ[ℝ] (Jᵣ → ℝ))
    (hx : ∀ X : a, (D₀ (X : 𝔤) : M₀) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal Function.Embedding.inr (x X))
        (orthogonalProductSplitDiagonal Function.Embedding.inr (x X))ᵀ 0)
    (u : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB Jᵣ ℝ)).root)
    (hu : ∀ (α : a.root) (X : a), α.1 X = (u α).1 (typeBDiagonalLinearEquiv (-(x X))))
    (f₀ : G →* M₀ˣ) (hf₀ : ContMDiff IG 𝓘(ℝ, M₀) ∞ f₀)
    (hdf₀ : ∀ X, matrixGroupLieDifferential f₀ hf₀ X = (D₀ X : M₀)) :
    let CL' := typeBPositiveCoordinateCover CL
    let hpL' := typeBPositiveCoordinateCover_isCoveringMap CL hpL
    let π := Representation.tprod (ρ.comp (MonoidHom.fst L R)) (σ.comp (MonoidHom.snd L R))
    letI := typeACoveredCompactChartedSpace CL' hpL'; letI := typeACoveredCompactLieGroup CL' hpL'
    letI := typeACoveredCompactChartedSpace CR hpR; letI := typeACoveredCompactLieGroup CR hpR
    ∀ (j : L × R →* G) (hblock : ∀ k, (f₀ (j k) : M₀) =
        orthogonalProductBlockMatrix (CL.proj k.1, CR.proj k.2))
      (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤) (γ : a.root → ℝ → L × R)
      (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := (Iₗ).prod Iᵣ) a j θ hθ hθi α (φ α))
      (hγ : ∀ α, IsNormalizedRootRotation (IG := IG) (IK := (Iₗ).prod Iᵣ) j (φ α) (γ α))
      (hρ : IsSmoothFiniteRepresentation (I := Iₗ) inferInstance ρ)
      (hσ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance σ)
      (hπ : IsSmoothFiniteRepresentation (I := (Iₗ).prod Iᵣ) inferInstance π),
      (∀ α z, (imaginaryFiniteRepresentationDifferential inferInstance π hπ
        (rootCompactGenerator (γ α) (hγ α).2.1)).HasEigenvalue z → ‖z‖ ≤ 2) →
      ρ CL.z = 1 ∧ CR.IsGenuine σ ∧
      ∃ fS : Uₗ, HasRepresentationLevelAtMost (I := Iₗ) inferInstance ρ hρ
          (fun _ : Unit ↦ rootCompactGenerator (I := Iₗ)
            (typeACoveredCompactPlaneRotation CL' hpL' fS)
            (typeACoveredCompactPlaneRotation_zero CL' hpL' fS)) 1 ∧
        ((ρ = 1 ∧ HasRepresentationLevelAtMost (I := Iᵣ) inferInstance σ hσ
          (fun fR : Uᵣ ↦ rootCompactGenerator (I := Iᵣ) (typeACoveredCompactPlaneRotation CR hpR fR)
            (typeACoveredCompactPlaneRotation_zero CR hpR fR)) (3 / 2)) ∨
         HasRepresentationLevelAtMost (I := Iᵣ) inferInstance σ hσ
          (fun fR : Uᵣ ↦ rootCompactGenerator (I := Iᵣ) (typeACoveredCompactPlaneRotation CR hpR fR)
            (typeACoveredCompactPlaneRotation_zero CR hpR fR)) (1 / 2)) := by
  intro CL' hpL' π; letI := typeACoveredCompactChartedSpace CL' hpL'
  letI := typeACoveredCompactLieGroup CL' hpL'; letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR; intro j hblock φ γ hφ hγ hρ hσ hπ hbound
  let j₀ : Jᵣ := ⟨0, by omega⟩
  let j₁ : Jᵣ := ⟨1, by omega⟩
  have hne : j₀ ≠ j₁ := fun he ↦ (by norm_num : (0 : ℕ) ≠ 1) (congrArg Fin.val he)
  obtain ⟨q₀, _, _⟩ := exists_typeA_planeIndexEquiv j₀ j₁ hne; let idG := MonoidHom.id G
  have hid (X : 𝔤) : LieGroups.homLieDifferential (I := IG) (J := IG) idG X = X :=
    DFunLike.congr_fun (LieGroups.homLieDifferential_id (I := IG) (G := G)) X
  have hidS : Function.Surjective (LieGroups.homLieDifferential (I := IG) (J := IG) idG) :=
    fun X ↦ ⟨X, hid X⟩
  have hDf (X : 𝔤) : matrixGroupLieDifferential f₀ hf₀ X =
      (D₀ (LieGroups.homLieDifferential (I := IG) (J := IG) idG X) : M₀) := by
    rw [hid, hdf₀]
  obtain ⟨eL, eS, eR, hlong, hshort⟩ := exists_typeB_referenceCompactCurves
    j a θ hθ hθi hneg φ hφ γ hγ D₀ hDθ x hx u hu q₀
    idG contMDiff_id Function.injective_id hidS f₀ hf₀ hDf
    (fun α t ↦ j (γ α t)) (fun _ _ ↦ rfl)
    (fun α t ↦ (CL.proj (γ α t).1, CR.proj (γ α t).2))
    (fun α t ↦ hblock (γ α t))
  exact typeBOriginalProduct_petite_factor_dichotomy CL hpL CR hpR ER hzER hxER
    ρ σ δ i m hm hδ f hf hg γ (fun α ↦ (hγ α).2.1)
    eL eS eR hlong hshort hρ hσ hπ (fun α ↦ (hγ α).1) hbound

end Langlands.RealCoveringGroups
