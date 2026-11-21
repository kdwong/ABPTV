import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalTensorSimultaneousRotation

/-! # Bounds on the two compact factors from simultaneous rotations -/

noncomputable section

open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

local instance externalTensorPairedWeightsRealModule (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V :=
  Module.restrictScalars ℝ ℂ V

local instance externalTensorPairedWeightsScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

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

end Langlands.RealCoveringGroups
