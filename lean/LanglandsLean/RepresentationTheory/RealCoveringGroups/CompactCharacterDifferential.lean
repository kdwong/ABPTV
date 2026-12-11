import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInductionStages
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicCompactSpectrum
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
Home node: unitary_shimura.metaplectic_determinant_twists.
# Differential of a compact character twist

Along a smooth curve through the identity, the derivative of a scalar
character contributes a scalar summand to the orbit differential.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

variable {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- A smooth character preserves smoothness of finite-dimensional
representations under a scalar twist. -/
theorem isSmoothFiniteRepresentation_scalarCharacterTwist
    (χ : K →* ℂˣ) (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g ↦ (χ g : ℂ)))
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ) :
    IsSmoothFiniteRepresentation (I := I) hV (scalarCharacterTwist χ ρ) := by
  let := hV
  let e := (Module.finBasis ℂ V).equivFun
  apply (isSmoothFiniteRepresentation_iff_contMDiff hV _ e).mpr
  intro v
  have h := (isSmoothFiniteRepresentation_iff_contMDiff hV _ e).mp hρ v
  apply contMDiff_pi_space.mpr
  intro i
  let : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := ⟨by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contDiff_mul.contMDiff⟩
  convert hχ.mul (contMDiff_pi_space.mp h i) using 1
  funext g
  exact congrFun (map_smul e (χ g : ℂ) (ρ g v)) i

set_option backward.isDefEq.respectTransparency false in
/-- The imaginary differential of a scalar twist differs from the original
one by $i$ times the derivative of the character along the given curve. -/
theorem imaginaryFiniteRepresentationDifferential_scalarCharacterTwist_apply
    (χ : K →* ℂˣ) (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hρ' : IsSmoothFiniteRepresentation (I := I) hV (scalarCharacterTwist χ ρ))
    (γ : ℝ → K) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h₀ : γ 0 = 1)
    (b : ℂ) (hb : HasDerivAt (fun t ↦ (χ (γ t) : ℂ)) b 0) (v : V) :
    imaginaryFiniteRepresentationDifferential hV (scalarCharacterTwist χ ρ) hρ'
        (rootCompactGenerator γ h₀) v =
      imaginaryFiniteRepresentationDifferential hV ρ hρ (rootCompactGenerator γ h₀) v +
        (Complex.I * b) • v := by
  let := hV
  let e := (Module.finBasis ℂ V).equivFun
  let D := rootCompactGenerator (I := I) γ h₀
  have h := hb.smul (orbit_hasDerivAt_zero hV ρ hρ e γ hγ h₀ v)
  have hχ₀ : (χ (γ 0) : ℂ) = 1 := by simp [h₀]
  have hρ₀ : ρ (γ 0) v = v := by simp [h₀]
  rw [hχ₀, one_smul, hρ₀] at h
  have he : (fun t ↦ (χ (γ t) : ℂ) • e (ρ (γ t) v)) =
      fun t ↦ e (scalarCharacterTwist χ ρ (γ t) v) := by
    funext t
    exact (map_smul e (χ (γ t) : ℂ) (ρ (γ t) v)).symm
  change HasDerivAt (fun t ↦ (χ (γ t) : ℂ) • e (ρ (γ t) v)) _ 0 at h
  rw [he] at h
  have hD : finiteOrbitDerivative hV (scalarCharacterTwist χ ρ) v D =
      finiteOrbitDerivative hV ρ v D + b • v := by
    apply e.injective
    rw [map_add, map_smul]
    exact (orbit_hasDerivAt_zero hV _ hρ' e γ hγ h₀ v).unique h
  change Complex.I • finiteOrbitDerivative hV (scalarCharacterTwist χ ρ) v D =
    Complex.I • finiteOrbitDerivative hV ρ v D + (Complex.I * b) • v
  rw [hD, smul_add, smul_smul]

/-- A scalar character translates the eigenvalues of the imaginary
differential by the same scalar by which it translates the differential.

Blueprint: unitary_shimura.metaplectic_determinant_twists
-/
theorem imaginaryFiniteRepresentationDifferential_scalarCharacterTwist_hasEigenvalue_iff
    (χ : K →* ℂˣ) (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hρ' : IsSmoothFiniteRepresentation (I := I) hV (scalarCharacterTwist χ ρ))
    (γ : ℝ → K) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h₀ : γ 0 = 1)
    (b : ℂ) (hb : HasDerivAt (fun t ↦ (χ (γ t) : ℂ)) b 0) (z : ℂ) :
    (imaginaryFiniteRepresentationDifferential hV (scalarCharacterTwist χ ρ) hρ'
        (rootCompactGenerator γ h₀)).HasEigenvalue (z + Complex.I * b) ↔
      (imaginaryFiniteRepresentationDifferential hV ρ hρ
        (rootCompactGenerator γ h₀)).HasEigenvalue z := by
  have h : imaginaryFiniteRepresentationDifferential hV (scalarCharacterTwist χ ρ) hρ'
      (rootCompactGenerator γ h₀) =
      imaginaryFiniteRepresentationDifferential hV ρ hρ (rootCompactGenerator γ h₀) +
        (Complex.I * b) • LinearMap.id := LinearMap.ext
    (imaginaryFiniteRepresentationDifferential_scalarCharacterTwist_apply χ hV ρ hρ hρ' γ hγ h₀ b hb)
  rw [h, Module.End.hasEigenvalue_add_iff, add_sub_cancel_right]

/-- The level-two norm bound for an integral eigenvalue translated by either half sign. -/
theorem norm_shifted_intCast_le_two_iff (positive : Bool) (k : ℤ) :
    ‖(k : ℂ) + (if positive then 1 else -1) / 2‖ ≤ 2 ↔
      |2 * k + (if positive then 1 else -1)| ≤ (4 : ℤ) := by
  let s : ℤ := if positive then 1 else -1
  have hc : (if positive then (1 : ℂ) else -1) = (s : ℂ) := by cases positive <;> simp [s]
  have hr : ((k : ℂ) + (s : ℂ) / 2) = ((k : ℝ) + (s : ℝ) / 2 : ℝ) := by push_cast; rfl
  have he : (|2 * k + s| : ℤ) ≤ 4 ↔ |2 * (k : ℝ) + (s : ℝ)| ≤ 4 := by exact_mod_cast Iff.rfl
  rw [hc, hr, Complex.norm_real, Real.norm_eq_abs, he]; rw [abs_le, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- If an integral phase eigenvalue shifted by either half-integer sign
satisfies the level-two bound, the original integral eigenvalue satisfies it. -/
theorem norm_intCast_le_two_of_metaplectic_shift (positive : Bool) (a : ℤ)
    (h : ‖(a : ℂ) + (if positive then 1 else -1) / 2‖ ≤ 2) : ‖(a : ℂ)‖ ≤ 2 := by
  have hb := abs_le.mp ((norm_shifted_intCast_le_two_iff positive a).mp h)
  have hs : (if positive then (1 : ℤ) else -1) = 1 ∨
      (if positive then (1 : ℤ) else -1) = -1 := by cases positive <;> simp
  rw [Complex.norm_intCast]
  exact_mod_cast (show |a| ≤ (2 : ℤ) by rw [abs_le]; omega)

end Langlands.RealCoveringGroups
