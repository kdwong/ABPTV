import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalTensorSimultaneousRotation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationLevelRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACayleyRotations

/-! # Propagation of spectral level bounds to the orthogonal coordinate planes -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open scoped Manifold ContDiff TensorProduct

attribute [local instance] complexModuleReal complexModuleScalarTower

variable {E F X Y K L V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Y]
  {I : ModelWithCorners ℝ E X} {J : ModelWithCorners ℝ F Y}
  [Group K] [TopologicalSpace K] [ChartedSpace X K]
  [Group L] [TopologicalSpace L] [ChartedSpace Y L]
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]

set_option backward.isDefEq.respectTransparency false in
/-- A level-two bound on a rotation with twice the speed in the first
factor and constant second factor bounds the first factor's weights by one.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem externalTensor_leftWeights_le_one_of_doubled_rotation [Nontrivial W]
    (ρ : Representation ℂ K V) (σ : Representation ℂ L W)
    (hρ : IsSmoothFiniteRepresentation (I := I) inferInstance ρ)
    (hσ : IsSmoothFiniteRepresentation (I := J) inferInstance σ)
    (hπ : IsSmoothFiniteRepresentation (I := I.prod J) inferInstance
      (Representation.tprod (ρ.comp (MonoidHom.fst K L)) (σ.comp (MonoidHom.snd K L))))
    (γ : ℝ → K) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (h₀ : γ 0 = 1) (hm : ∀ s t, γ (s + t) = γ s * γ t)
    (hl : ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance _ hπ
      (rootCompactGenerator (I := I.prod J) (fun t : ℝ ↦ (γ (2 * t), (1 : L)))
        (Prod.ext (by simpa using h₀) rfl))).HasEigenvalue z → ‖z‖ ≤ 2)
    (z : ℂ) (hz : (imaginaryFiniteRepresentationDifferential inferInstance ρ hρ
      (rootCompactGenerator γ h₀)).HasEigenvalue z) : ‖z‖ ≤ 1 := by
  let η : ℝ → L := fun _ ↦ 1
  have hη₀ : η 0 = 1 := rfl
  obtain ⟨b, hb⟩ := (imaginaryFiniteRepresentationDifferential inferInstance σ hσ
    (rootCompactGenerator η hη₀)).exists_eigenvalue
  have hw := externalTensor_hasEigenvalue_scaled_rotations ρ σ hρ hσ hπ γ η hγ
    contMDiff_const h₀ hη₀ hm (by intros; simp [η]) 2 0 hz hb
  have hbound : ‖(2 : ℂ) * z‖ ≤ 2 := by
    apply hl
    simpa only [Complex.ofReal_ofNat, Complex.ofReal_zero, zero_mul, add_zero] using hw
  rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at hbound
  linarith

private theorem one_le_norm_of_nonzero_integral {z : ℂ} (hz : z ≠ 0)
    (hi : ∃ n : ℤ, z = (n : ℂ)) : 1 ≤ ‖z‖ := by
  obtain ⟨n, rfl⟩ := hi
  have hn : n ≠ 0 := by
    intro hn
    simp [hn] at hz
  have hp : 0 < |n| := abs_pos.mpr hn
  have hm : 1 ≤ |n| := by omega
  rw [Complex.norm_intCast]
  exact_mod_cast hm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1900000 in
/-- For two nonempty families of two-pi-periodic plane rotations, suppose
the external tensor representation has level at most two on each pair
in both simultaneous orientations. Each factor has weights bounded
by two. Either both factors have weights bounded by one or every
weight in at least one of the factors vanishes.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem externalTensor_pairedPeriodicWeightBounds {ι κ : Type*}
    [Nonempty ι] [Nonempty κ] [Nontrivial V] [Nontrivial W]
    (ρ : Representation ℂ K V) (σ : Representation ℂ L W)
    (hρ : IsSmoothFiniteRepresentation (I := I) inferInstance ρ)
    (hσ : IsSmoothFiniteRepresentation (I := J) inferInstance σ)
    (hπ : IsSmoothFiniteRepresentation (I := I.prod J) inferInstance
      (Representation.tprod (ρ.comp (MonoidHom.fst K L)) (σ.comp (MonoidHom.snd K L))))
    (γ : ι → ℝ → K) (η : κ → ℝ → L)
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (hη : ∀ j, ContMDiff 𝓘(ℝ, ℝ) J ∞ (η j))
    (hγ₀ : ∀ i, γ i 0 = 1) (hη₀ : ∀ j, η j 0 = 1)
    (hγmul : ∀ i s t, γ i (s + t) = γ i s * γ i t)
    (hηmul : ∀ j s t, η j (s + t) = η j s * η j t)
    (hγp : ∀ i, γ i (2 * Real.pi) = 1) (hηp : ∀ j, η j (2 * Real.pi) = 1)
    (hl : ∀ i j (d : ℝ), d = 1 ∨ d = -1 →
      let ξ : ℝ → K × L := fun t ↦ (γ i t, η j (d * t))
      let hξ : ξ 0 = 1 := Prod.ext (hγ₀ i) (by simp [ξ, hη₀])
      ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance _ hπ
        (rootCompactGenerator ξ hξ)).HasEigenvalue z → ‖z‖ ≤ 2) :
    let D (i : ι) := imaginaryFiniteRepresentationDifferential inferInstance ρ hρ
      (rootCompactGenerator (γ i) (hγ₀ i))
    let E (j : κ) := imaginaryFiniteRepresentationDifferential inferInstance σ hσ
      (rootCompactGenerator (η j) (hη₀ j))
    let B₁ (n : ℝ) := ∀ i z, (D i).HasEigenvalue z → ‖z‖ ≤ n
    let B₂ (n : ℝ) := ∀ j z, (E j).HasEigenvalue z → ‖z‖ ≤ n
    B₁ 2 ∧ B₂ 2 ∧ ((B₁ 1 ∧ B₂ 1) ∨ B₁ 0 ∨ B₂ 0) := by
  intro D E B₁ B₂
  have hD (i : ι) (z : ℂ) (hz : (D i).HasEigenvalue z) : ∃ n : ℤ, z = (n : ℂ) :=
    two_pi_period_imaginary_eigenvalue inferInstance ρ hρ (γ i) (hγ i) (hγ₀ i)
      (hγmul i) (hγp i) z hz
  have hE (j : κ) (z : ℂ) (hz : (E j).HasEigenvalue z) : ∃ n : ℤ, z = (n : ℂ) :=
    two_pi_period_imaginary_eigenvalue inferInstance σ hσ (η j) (hη j) (hη₀ j)
      (hηmul j) (hηp j) z hz
  have hpair (i j) (a b : ℂ) (ha : (D i).HasEigenvalue a) (hb : (E j).HasEigenvalue b) :
      ‖a‖ + ‖b‖ ≤ 2 := by
    obtain ⟨m, rfl⟩ := hD i a ha
    obtain ⟨n, rfl⟩ := hE j b hb
    have hs := externalTensor_absIntegerWeights_le_two_of_long_rotations ρ σ hρ hσ hπ
      (γ i) (η j) (hγ i) (hη j) (hγ₀ i) (hη₀ j) (hγmul i) (hηmul j) (hl i j) ha hb
    rw [Complex.norm_intCast, Complex.norm_intCast]
    exact_mod_cast hs
  refine ⟨?_, ?_, ?_⟩
  · intro i a ha
    let j : κ := Classical.choice inferInstance
    obtain ⟨b, hb⟩ := (E j).exists_eigenvalue
    have hab := hpair i j a b ha hb
    linarith [norm_nonneg b]
  · intro j b hb
    let i : ι := Classical.choice inferInstance
    obtain ⟨a, ha⟩ := (D i).exists_eigenvalue
    have hab := hpair i j a b ha hb
    linarith [norm_nonneg a]
  · by_cases h₁ : ∃ i a, (D i).HasEigenvalue a ∧ a ≠ 0
    · by_cases h₂ : ∃ j b, (E j).HasEigenvalue b ∧ b ≠ 0
      · obtain ⟨i, a, ha, ha₀⟩ := h₁
        obtain ⟨j, b, hb, hb₀⟩ := h₂
        have ha₁ := one_le_norm_of_nonzero_integral ha₀ (hD i a ha)
        have hb₁ := one_le_norm_of_nonzero_integral hb₀ (hE j b hb)
        exact Or.inl ⟨fun i' a' ha' ↦ by linarith [hpair i' j a' b ha' hb],
          fun j' b' hb' ↦ by linarith [hpair i j' a b' ha hb']⟩
      · refine Or.inr (Or.inr fun j b hb ↦ ?_)
        have he : b = 0 := by_contra fun hz ↦ h₂ ⟨j, b, hb, hz⟩
        simp [he]
    · refine Or.inr (Or.inl fun i a ha ↦ ?_)
      have he : a = 0 := by_contra fun hz ↦ h₁ ⟨i, a, ha, hz⟩
      simp [he]

end

open Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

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

attribute [local instance] complexModuleReal complexModuleScalarTower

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
