import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInductionStages
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantHermitianForms
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Unitarity of the split central character

The character of the connected split centre has the form
`z ↦ Complex.exp (ν (log z))`. Its unitarity is the vanishing of
the real part of the parameter on the Lie algebra of the centre.

The home entry is `unitary_shimura.split_central_character_unitarity`.
-/

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Z A A' : Type*} [Group Z] [AddCommGroup A] [Module ℝ A]
  [AddCommGroup A'] [Module ℝ A']

/-- For a surjective split logarithm, the exponential character has
absolute value one precisely when the parameter is purely imaginary.

Blueprint: unitary_shimura.split_central_character_unitarity
-/
theorem norm_splitExponentialCharacter_eq_one_iff
    (logZ : Z →* Multiplicative A) (hs : Function.Surjective logZ) (ν : A →ₗ[ℝ] ℂ) :
    (∀ z : Z, ‖(splitExponentialCharacter logZ ν z : ℂ)‖ = 1) ↔
      ∀ X : A, (ν X).re = 0 := by
  have h (z : Z) :
      ‖(splitExponentialCharacter logZ ν z : ℂ)‖ = 1 ↔ (ν (logZ z).toAdd).re = 0 := by
    change ‖Complex.exp (ν (logZ z).toAdd)‖ = 1 ↔ _
    rw [Complex.norm_exp, Real.exp_eq_one_iff]
  constructor
  · intro hunit X
    obtain ⟨z, hz⟩ := hs (Multiplicative.ofAdd X)
    simpa [hz] using (h z).mp (hunit z)
  · intro him z
    exact (h z).mpr (him _)

/-- A surjective real differential between the split central Lie algebras
preserves and reflects the purely imaginary parameter condition.

Blueprint: unitary_shimura.split_central_character_unitarity
-/
theorem re_parameterPullback_eq_zero_iff
    (D : A' →ₗ[ℝ] A) (hD : Function.Surjective D) (ν : A →ₗ[ℝ] ℂ) :
    (∀ X : A', ((ν.comp D) X).re = 0) ↔ ∀ X : A, (ν X).re = 0 := by
  constructor
  · intro h X
    obtain ⟨Y, rfl⟩ := hD X
    exact h Y
  · intro h X
    exact h (D X)

/-- The scalar infinitesimal action on the split central line with trivial
compact action is unitarizable exactly for a purely imaginary parameter.

Blueprint: unitary_shimura.split_central_character_unitarity
-/
theorem isUnitarizable_splitCentralLine_iff {K L : Type*} [Group K] [LieRing L] [LieAlgebra ℝ L]
    (ν : L →ₗ[ℝ] ℂ) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ ℂ)
    (hσ : ∀ X z, σ X z = ν X • z) :
    IsUnitarizable (Representation.trivial ℂ K ℂ) σ ↔ ∀ X, (ν X).re = 0 := by
  have sum_conj (z : ℂ) : star z + z = (2 * z.re : ℝ) := by
    exact Complex.ext (by simp [two_mul]) (by simp)
  constructor
  · rintro ⟨c, _, hc⟩ X
    let : InnerProductSpace.Core ℂ ℂ := c
    have h := hc X 1 1
    rw [hσ, c.smul_left, InnerProductSpace.Core.inner_smul_right, ← add_mul] at h
    have h₀ : c.inner 1 1 ≠ 0 := fun hh ↦ one_ne_zero (c.definite 1 hh)
    have he := (mul_eq_zero.mp h).resolve_right h₀
    change star (ν X) + ν X = 0 at he
    rw [sum_conj] at he
    have hre := congrArg Complex.re he
    simp only [Complex.ofReal_re, Complex.zero_re] at hre
    exact (mul_eq_zero.mp hre).resolve_left two_ne_zero
  · intro h
    let c : InnerProductSpace.Core ℂ ℂ := InnerProductSpace.toCore
    let : InnerProductSpace.Core ℂ ℂ := c
    refine ⟨c, fun _ _ _ ↦ rfl, fun X v w ↦ ?_⟩
    change c.inner (σ X v) w + c.inner v (σ X w) = 0
    rw [hσ, hσ, c.smul_left, InnerProductSpace.Core.inner_smul_right, ← add_mul]
    change (star (ν X) + ν X) * c.inner v w = 0
    rw [sum_conj, h X]
    simp

end Langlands.RealCoveringGroups
