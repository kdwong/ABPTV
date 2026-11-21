import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationLevelRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalTensorPairedWeightBounds
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACayleyRotations

/-! # Propagation of spectral level bounds to the orthogonal coordinate planes -/

noncomputable section

open Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {P Q U V : Type*} [Fintype P] [Fintype Q] [Fintype U] [Fintype V]
  [DecidableEq P] [DecidableEq Q] [DecidableEq U] [DecidableEq V]

local notation "K₁" => Matrix.specialOrthogonalGroup P ℝ
local notation "K₂" => Matrix.specialOrthogonalGroup Q ℝ
local notation "S₁" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so P ℝ)
local notation "S₂" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Q ℝ)
local notation "I₁₂" => (ModelWithCorners.prod 𝓘(ℝ, ↥S₁) 𝓘(ℝ, ↥S₂))

/-- The pair of unit-speed coordinate-plane rotations, with relative
speed $d$ in the second factor.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
def orthogonalPairedPlaneRotation (e : (Fin 2 ⊕ U) ≃ P) (f : (Fin 2 ⊕ V) ≃ Q)
    (d t : ℝ) : ↥K₁ × ↥K₂ :=
  (typeACompactPlaneRotation e t, typeACompactPlaneRotation f (d * t))

/-- The paired curve has value one at zero.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalPairedPlaneRotation_zero (e : (Fin 2 ⊕ U) ≃ P) (f : (Fin 2 ⊕ V) ≃ Q)
    (d : ℝ) : orthogonalPairedPlaneRotation e f d 0 = 1 := by
  apply Prod.ext <;> simp [orthogonalPairedPlaneRotation]

private theorem contMDiff_parameter_mul (d : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ ↦ d * t) := by
  rw [contMDiff_iff_contDiff]
  fun_prop

/-- The paired curve is smooth in the product Cayley atlas.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem contMDiff_orthogonalPairedPlaneRotation (e : (Fin 2 ⊕ U) ≃ P) (f : (Fin 2 ⊕ V) ≃ Q)
    (d : ℝ) : ContMDiff 𝓘(ℝ, ℝ) I₁₂ ∞ (orthogonalPairedPlaneRotation e f d) :=
  (contMDiff_typeACompactPlaneRotation_cayley e).prodMk
    ((contMDiff_typeACompactPlaneRotation_cayley f).comp (contMDiff_parameter_mul d))

omit [Fintype V] [DecidableEq V] in
/-- The positive coordinate plane rotates at twice the parameter
while the negative factor is fixed.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
def orthogonalDoubledPlaneRotation (e : (Fin 2 ⊕ U) ≃ P) (t : ℝ) : ↥K₁ × ↥K₂ :=
  (typeACompactPlaneRotation e (2 * t), 1)

omit [Fintype V] [DecidableEq V] in
/-- The doubled curve has value one at zero.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalDoubledPlaneRotation_zero (e : (Fin 2 ⊕ U) ≃ P) :
    orthogonalDoubledPlaneRotation (Q := Q) e 0 = 1 := by
  apply Prod.ext <;> simp [orthogonalDoubledPlaneRotation]

omit [Fintype V] [DecidableEq V] in
/-- The doubled curve is smooth in the product Cayley atlas.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem contMDiff_orthogonalDoubledPlaneRotation (e : (Fin 2 ⊕ U) ≃ P) :
    ContMDiff 𝓘(ℝ, ℝ) I₁₂ ∞ (orthogonalDoubledPlaneRotation (Q := Q) e) :=
  ((contMDiff_typeACompactPlaneRotation_cayley e).comp
    (contMDiff_parameter_mul 2)).prodMk contMDiff_const

variable {U' V' W : Type*} [Fintype U'] [DecidableEq U'] [Fintype V'] [DecidableEq V']
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A bound for both relative orientations on one pair of coordinate
planes gives the same bound on every pair in both orientations.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalPairedPlaneRotation_normBound_all
    (hW : Module.Finite ℂ W) (ρ : Representation ℂ (↥K₁ × ↥K₂) W)
    (hρ : IsSmoothFiniteRepresentation (I := I₁₂) hW ρ)
    (e : (Fin 2 ⊕ U) ≃ P) (f : (Fin 2 ⊕ V) ≃ Q)
    (e' : (Fin 2 ⊕ U') ≃ P) (f' : (Fin 2 ⊕ V') ≃ Q) (c : ℝ)
    (hl : ∀ d : ℝ, d = 1 ∨ d = -1 →
      ∀ z, (imaginaryFiniteRepresentationDifferential hW ρ hρ
        (rootCompactGenerator (orthogonalPairedPlaneRotation e f d)
          (orthogonalPairedPlaneRotation_zero e f d))).HasEigenvalue z → ‖z‖ ≤ c)
    (d : ℝ) (hd : d = 1 ∨ d = -1) :
    ∀ z, (imaginaryFiniteRepresentationDifferential hW ρ hρ
      (rootCompactGenerator (orthogonalPairedPlaneRotation e' f' d)
        (orthogonalPairedPlaneRotation_zero e' f' d))).HasEigenvalue z → ‖z‖ ≤ c := by
  obtain ⟨g, u, hu, hg⟩ := exists_typeACompactPlaneRotation_conjugate e e'
  obtain ⟨g', v, hv, hg'⟩ := exists_typeACompactPlaneRotation_conjugate f f'
  let d' := v * d * u
  have hd' : d' = 1 ∨ d' = -1 := by
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> rcases hd with hd | hd <;>
      norm_num [d', hu, hv, hd]
  have hu₂ : u * u = 1 := by rcases hu with rfl | rfl <;> norm_num
  have hparam (t : ℝ) : d' * (u * t) = v * (d * t) := by
    calc
      d' * (u * t) = (v * d) * ((u * u) * t) := by dsimp [d']; ring
      _ = v * (d * t) := by rw [hu₂, one_mul, mul_assoc]
  have hcurve (t : ℝ) : orthogonalPairedPlaneRotation e' f' d t =
      (g, g') * orthogonalPairedPlaneRotation e f d' (u * t) * (g, g')⁻¹ := by
    apply Prod.ext
    · exact hg t
    · change typeACompactPlaneRotation f' (d * t) =
        g' * typeACompactPlaneRotation f (d' * (u * t)) * g'⁻¹
      rw [hparam]
      exact hg' (d * t)
  exact rotationSpectralNormBound_of_conjugate_time_sign hW ρ hρ
    (orthogonalPairedPlaneRotation e f d') (orthogonalPairedPlaneRotation e' f' d)
    (contMDiff_orthogonalPairedPlaneRotation e f d')
    (contMDiff_orthogonalPairedPlaneRotation e' f' d)
    (orthogonalPairedPlaneRotation_zero e f d') (orthogonalPairedPlaneRotation_zero e' f' d)
    (g, g') u hu hcurve c (hl d' hd')

omit [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The spectral bound on the doubled rotation in one positive plane
extends to every positive plane.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalDoubledPlaneRotation_normBound_all
    (hW : Module.Finite ℂ W) (ρ : Representation ℂ (↥K₁ × ↥K₂) W)
    (hρ : IsSmoothFiniteRepresentation (I := I₁₂) hW ρ)
    (e : (Fin 2 ⊕ U) ≃ P) (e' : (Fin 2 ⊕ U') ≃ P) (c : ℝ)
    (hl : ∀ z, (imaginaryFiniteRepresentationDifferential hW ρ hρ
      (rootCompactGenerator (orthogonalDoubledPlaneRotation (Q := Q) e)
        (orthogonalDoubledPlaneRotation_zero e))).HasEigenvalue z → ‖z‖ ≤ c) :
    ∀ z, (imaginaryFiniteRepresentationDifferential hW ρ hρ
      (rootCompactGenerator (orthogonalDoubledPlaneRotation (Q := Q) e')
        (orthogonalDoubledPlaneRotation_zero e'))).HasEigenvalue z → ‖z‖ ≤ c := by
  obtain ⟨g, u, hu, hg⟩ := exists_typeACompactPlaneRotation_conjugate e e'
  let x : ↥K₁ × ↥K₂ := (g, 1)
  have hcurve (t : ℝ) : orthogonalDoubledPlaneRotation (Q := Q) e' t =
      x * orthogonalDoubledPlaneRotation e (u * t) * x⁻¹ := by
    apply Prod.ext
    · change typeACompactPlaneRotation e' (2 * t) = g * typeACompactPlaneRotation e
        (2 * (u * t)) * g⁻¹
      rw [show 2 * (u * t) = u * (2 * t) by ring]
      exact hg (2 * t)
    · change (1 : ↥K₂) = 1 * 1 * 1⁻¹
      simp
  exact rotationSpectralNormBound_of_conjugate_time_sign hW ρ hρ
    (orthogonalDoubledPlaneRotation e) (orthogonalDoubledPlaneRotation e')
    (contMDiff_orthogonalDoubledPlaneRotation e) (contMDiff_orthogonalDoubledPlaneRotation e')
    (orthogonalDoubledPlaneRotation_zero e) (orthogonalDoubledPlaneRotation_zero e')
    x u hu hcurve c hl

section FactorWeights

local instance factorWeightsRealModule (A : Type*) [AddCommGroup A] [Module ℂ A] : Module ℝ A :=
  Module.restrictScalars ℝ ℂ A

local instance factorWeightsScalarTower (A : Type*) [AddCommGroup A] [Module ℂ A] :
    IsScalarTower ℝ ℂ A :=
  IsScalarTower.restrictScalars ℝ ℂ A

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [Module.Finite ℂ A]
  [AddCommGroup B] [Module ℂ B] [Module.Finite ℂ B]

omit [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- In the standard orthogonal product, the two level bounds on a reference
pair of long rotations give the compact-factor weight alternatives on any
two nonempty families of coordinate planes.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem externalTensor_orthogonalPairedPlaneWeightBounds {ι κ : Type*}
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [Nontrivial B]
    (ρ : Representation ℂ ↥K₁ A) (σ : Representation ℂ ↥K₂ B)
    (hρ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, ↥S₁)) inferInstance ρ)
    (hσ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, ↥S₂)) inferInstance σ)
    (hπ : IsSmoothFiniteRepresentation (I := I₁₂) inferInstance
      (Representation.tprod (ρ.comp (MonoidHom.fst ↥K₁ ↥K₂))
        (σ.comp (MonoidHom.snd ↥K₁ ↥K₂))))
    (e : (Fin 2 ⊕ U) ≃ P) (f : (Fin 2 ⊕ V) ≃ Q)
    (p : ι → (Fin 2 ⊕ U') ≃ P) (q : κ → (Fin 2 ⊕ V') ≃ Q)
    (hl : ∀ d : ℝ, d = 1 ∨ d = -1 →
      ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance _ hπ
        (rootCompactGenerator (orthogonalPairedPlaneRotation e f d)
          (orthogonalPairedPlaneRotation_zero e f d))).HasEigenvalue z → ‖z‖ ≤ 2) :
    let D₁ (i : ι) := imaginaryFiniteRepresentationDifferential inferInstance ρ hρ
      (rootCompactGenerator (typeACompactPlaneRotation (p i)) (typeACompactPlaneRotation_zero (p i)))
    let D₂ (j : κ) := imaginaryFiniteRepresentationDifferential inferInstance σ hσ
      (rootCompactGenerator (typeACompactPlaneRotation (q j)) (typeACompactPlaneRotation_zero (q j)))
    let B₁ (n : ℝ) := ∀ i z, (D₁ i).HasEigenvalue z → ‖z‖ ≤ n
    let B₂ (n : ℝ) := ∀ j z, (D₂ j).HasEigenvalue z → ‖z‖ ≤ n
    B₁ 2 ∧ B₂ 2 ∧ ((B₁ 1 ∧ B₂ 1) ∨ B₁ 0 ∨ B₂ 0) := by
  exact externalTensor_pairedPeriodicWeightBounds ρ σ hρ hσ hπ
    (fun i ↦ typeACompactPlaneRotation (p i)) (fun j ↦ typeACompactPlaneRotation (q j))
    (fun i ↦ contMDiff_typeACompactPlaneRotation_cayley (p i))
    (fun j ↦ contMDiff_typeACompactPlaneRotation_cayley (q j))
    (fun i ↦ typeACompactPlaneRotation_zero (p i)) (fun j ↦ typeACompactPlaneRotation_zero (q j))
    (fun i ↦ typeACompactPlaneRotation_add (p i)) (fun j ↦ typeACompactPlaneRotation_add (q j))
    (fun i ↦ typeACompactPlaneRotation_two_pi (p i)) (fun j ↦ typeACompactPlaneRotation_two_pi (q j))
    (fun i j d hd ↦ orthogonalPairedPlaneRotation_normBound_all inferInstance _ hπ e f
      (p i) (q j) 2 hl d hd)

omit [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
  [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A reference doubled rotation of level at most two forces all
positive-factor coordinate-plane weights to have absolute value at most one.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem externalTensor_orthogonalDoubledPlaneWeightBound [Nontrivial B]
    (ρ : Representation ℂ ↥K₁ A) (σ : Representation ℂ ↥K₂ B)
    (hρ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, ↥S₁)) inferInstance ρ)
    (hσ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, ↥S₂)) inferInstance σ)
    (hπ : IsSmoothFiniteRepresentation (I := I₁₂) inferInstance
      (Representation.tprod (ρ.comp (MonoidHom.fst ↥K₁ ↥K₂))
        (σ.comp (MonoidHom.snd ↥K₁ ↥K₂))))
    (e : (Fin 2 ⊕ U) ≃ P) (p : (Fin 2 ⊕ U') ≃ P)
    (hl : ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance _ hπ
      (rootCompactGenerator (orthogonalDoubledPlaneRotation (Q := Q) e)
        (orthogonalDoubledPlaneRotation_zero e))).HasEigenvalue z → ‖z‖ ≤ 2) :
    ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance ρ hρ
      (rootCompactGenerator (typeACompactPlaneRotation p)
        (typeACompactPlaneRotation_zero p))).HasEigenvalue z → ‖z‖ ≤ 1 :=
  externalTensor_leftWeights_le_one_of_doubled_rotation ρ σ hρ hσ hπ
    (typeACompactPlaneRotation p) (contMDiff_typeACompactPlaneRotation_cayley p)
    (typeACompactPlaneRotation_zero p) (typeACompactPlaneRotation_add p)
    (orthogonalDoubledPlaneRotation_normBound_all inferInstance _ hπ e p 2 hl)

end FactorWeights

end Langlands.RealCoveringGroups
