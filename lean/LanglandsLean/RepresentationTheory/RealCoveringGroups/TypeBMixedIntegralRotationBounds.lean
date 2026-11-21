import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalTensorSimultaneousRotation

/-! Bounds for the integral and half-integral compact factors in type B. -/

noncomputable section

open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

local instance mixedRotationRealModule (T : Type*) [AddCommGroup T] [Module ℂ T] :
    Module ℝ T := Module.restrictScalars ℝ ℂ T

local instance mixedRotationScalarTower (T : Type*) [AddCommGroup T] [Module ℂ T] :
    IsScalarTower ℝ ℂ T := IsScalarTower.restrictScalars ℝ ℂ T

variable {E F X Y K L V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Y]
  {I : ModelWithCorners ℝ E X} {J : ModelWithCorners ℝ F Y}
  [Group K] [TopologicalSpace K] [ChartedSpace X K]
  [Group L] [TopologicalSpace L] [ChartedSpace Y L]
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]

set_option backward.isDefEq.respectTransparency false in
/-- Level two on the two simultaneous orientations bounds the sum of
the absolute doubled weights by four, including half-integral weights. -/
theorem externalTensor_absDoubledWeights_le_four_of_long_rotations
    (ρ : Representation ℂ K V) (σ : Representation ℂ L W)
    (hρ : IsSmoothFiniteRepresentation (I := I) inferInstance ρ)
    (hσ : IsSmoothFiniteRepresentation (I := J) inferInstance σ)
    (hπ : IsSmoothFiniteRepresentation (I := I.prod J) inferInstance
      (Representation.tprod (ρ.comp (MonoidHom.fst K L)) (σ.comp (MonoidHom.snd K L))))
    (γ : ℝ → K) (η : ℝ → L)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hη : ContMDiff 𝓘(ℝ, ℝ) J ∞ η)
    (hγ₀ : γ 0 = 1) (hη₀ : η 0 = 1)
    (hγmul : ∀ s t, γ (s + t) = γ s * γ t)
    (hηmul : ∀ s t, η (s + t) = η s * η t)
    (hlevel : ∀ (d : ℝ), d = 1 ∨ d = -1 →
      let ξ : ℝ → K × L := fun t ↦ (γ t, η (d * t))
      let hξ₀ : ξ 0 = 1 := Prod.ext hγ₀ (by simp [ξ, hη₀])
      ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance _ hπ
        (rootCompactGenerator ξ hξ₀)).HasEigenvalue z → ‖z‖ ≤ 2)
    {a b : ℤ}
    (ha : (imaginaryFiniteRepresentationDifferential inferInstance ρ hρ
      (rootCompactGenerator γ hγ₀)).HasEigenvalue ((a : ℂ) / 2))
    (hb : (imaginaryFiniteRepresentationDifferential inferInstance σ hσ
      (rootCompactGenerator η hη₀)).HasEigenvalue ((b : ℂ) / 2)) :
    |a| + |b| ≤ 4 := by
  have hpos := externalTensor_hasEigenvalue_scaled_rotations ρ σ hρ hσ hπ γ η
    hγ hη hγ₀ hη₀ hγmul hηmul 1 1 ha hb
  have hneg := externalTensor_hasEigenvalue_scaled_rotations ρ σ hρ hσ hπ γ η
    hγ hη hγ₀ hη₀ hγmul hηmul 1 (-1) ha hb
  have hsum : ‖((a + b : ℤ) : ℂ) / 2‖ ≤ 2 := by
    apply hlevel 1 (Or.inl rfl)
    simpa only [Complex.ofReal_one, one_mul, Int.cast_add, add_div] using hpos
  have hsub : ‖((a - b : ℤ) : ℂ) / 2‖ ≤ 2 := by
    apply hlevel (-1) (Or.inr rfl)
    simpa only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_mul,
      Int.cast_sub, Int.cast_add, Int.cast_neg, sub_div, add_div, neg_div,
      sub_eq_add_neg] using hneg
  have htwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  rw [norm_div, htwo, Complex.norm_intCast] at hsum hsub
  have hs : |a + b| ≤ 4 := by
    have h : |((a + b : ℤ) : ℝ)| ≤ 4 := by linarith
    exact_mod_cast h
  have hd : |a - b| ≤ 4 := by
    have h : |((a - b : ℤ) : ℝ)| ≤ 4 := by linarith
    exact_mod_cast h
  rw [abs_le] at hs hd
  rcases le_or_gt 0 a with ha' | ha' <;> rcases le_or_gt 0 b with hb' | hb'
  all_goals simp only [abs_of_nonneg, abs_of_neg, *] <;> omega

/-- An integral left weight and a genuine half-integral right weight
subject to the short and long bounds have precisely these numerical possibilities. -/
theorem typeB_mixed_integral_doubled_weight_cases (a b : ℤ)
    (ha : Even a) (hb : Odd b) (hshort : |a| ≤ 2) (hlong : |a| + |b| ≤ 4) :
    (a = 0 ∧ (|b| = 1 ∨ |b| = 3)) ∨ (|a| = 2 ∧ |b| = 1) := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  rcases le_or_gt 0 a with ha' | ha'
  · rcases le_or_gt 0 b with hb' | hb'
    · simp only [abs_of_nonneg ha', abs_of_nonneg hb'] at hshort hlong ⊢
      omega
    · simp only [abs_of_nonneg ha', abs_of_neg hb'] at hshort hlong ⊢
      omega
  · rcases le_or_gt 0 b with hb' | hb'
    · simp only [abs_of_neg ha', abs_of_nonneg hb'] at hshort hlong ⊢
      omega
    · simp only [abs_of_neg ha', abs_of_neg hb'] at hshort hlong ⊢
      omega

end Langlands.RealCoveringGroups
