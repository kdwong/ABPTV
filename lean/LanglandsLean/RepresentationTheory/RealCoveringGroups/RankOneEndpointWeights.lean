import Mathlib.RepresentationTheory.Intertwining
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Endpoint equivariance and the minimal inducing weights

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
On a pseudospherical rotation the inducing weights are zero or the pair
one half and minus one half. Equivariance at the Cartan endpoint `r π`
selects the unique weight congruent to the source weight modulo two.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

private theorem endpoint_character_add_two (κ : ℝ) (n : ℤ) :
    Complex.exp (((((κ + 2 * (n : ℝ)) * Real.pi) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((((κ * Real.pi) : ℝ) : ℂ) * Complex.I) := by
  have he : (((((κ + 2 * (n : ℝ)) * Real.pi) : ℝ) : ℂ) * Complex.I) =
      ((((κ * Real.pi) : ℝ) : ℂ) * Complex.I) +
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem opposite_endpoint_characters_ne {κ : ℝ}
    (hκ : κ = 1 / 2 ∨ κ = -(1 / 2)) :
    Complex.exp ((((κ * Real.pi) : ℝ) : ℂ) * Complex.I) ≠
      Complex.exp ((((-κ * Real.pi) : ℝ) : ℂ) * Complex.I) := by
  have hp : Complex.exp (((((1 / 2 : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I) =
      Complex.I := by
    rw [show (((((1 / 2 : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I) =
      (Real.pi : ℂ) / 2 * Complex.I by push_cast; ring]
    exact Complex.exp_pi_div_two_mul_I
  have hm : Complex.exp (((((-(1 / 2) : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I) =
      -Complex.I := by
    rw [show (((((-(1 / 2) : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I) =
      (-(Real.pi : ℂ) / 2) * Complex.I by push_cast; ring]
    exact Complex.exp_neg_pi_div_two_mul_I
  rcases hκ with rfl | rfl
  · rw [hp, hm]
    intro h
    have hi := congrArg Complex.im h
    norm_num at hi
  · simp only [neg_neg]
    rw [hm, hp]
    intro h
    have hi := congrArg Complex.im h
    norm_num at hi

variable {K W : Type*} [Group K] [AddCommGroup W] [Module ℂ W]

/-- An eigenvector of the endpoint has the unique compatible pseudospherical rotation weight.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem rotation_weight_of_pseudospherical_endpoint
    (r : ℝ → K) (μ₀ : Representation ℂ K W) {κ : ℝ}
    (hκ : κ = 0 ∨ κ = 1 / 2 ∨ κ = -(1 / 2))
    (hweights : ∀ w : W, ∃ w₁ w₂ : W, w = w₁ + w₂ ∧
      (∀ t : ℝ, μ₀ (r t) w₁ =
        Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • w₁) ∧
      ∀ t : ℝ, μ₀ (r t) w₂ =
        Complex.exp (((-κ * t : ℝ) : ℂ) * Complex.I) • w₂)
    (w : W)
    (hw : μ₀ (r Real.pi) w =
      Complex.exp (((κ * Real.pi : ℝ) : ℂ) * Complex.I) • w) :
    ∀ t : ℝ, μ₀ (r t) w =
      Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • w := by
  obtain ⟨w₁, w₂, he, hp, hm⟩ := hweights w
  rcases hκ with hzero | hhalf
  · subst κ
    intro t
    rw [he, map_add, hp, hm]
    simp
  · have hne := opposite_endpoint_characters_ne hhalf
    rw [he, map_add, hp, hm, smul_add] at hw
    have hh : Complex.exp (((-κ * Real.pi : ℝ) : ℂ) * Complex.I) • w₂ =
        Complex.exp (((κ * Real.pi : ℝ) : ℂ) * Complex.I) • w₂ :=
      add_left_cancel hw
    have hz : (Complex.exp (((-κ * Real.pi : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((κ * Real.pi : ℝ) : ℂ) * Complex.I)) • w₂ = 0 := by
      rw [sub_smul, hh, sub_self]
    have hw₂ : w₂ = 0 := (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne.symm)
    rw [hw₂, add_zero] at he
    rw [he]
    exact hp

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Equivariance under the actual Cartan endpoint proves the target-weight condition.
The linear map is the existing representation intertwiner, restricted to the subgroup.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem intertwiner_rotation_weight_of_endpoint
    (C : Subgroup K) (r : ℝ → K) (hπ : r Real.pi ∈ C)
    (μ : Representation ℂ K V) (μ₀ : Representation ℂ K W) {κ : ℝ}
    (hκ : κ = 0 ∨ κ = 1 / 2 ∨ κ = -(1 / 2))
    (hweights : ∀ w : W, ∃ w₁ w₂ : W, w = w₁ + w₂ ∧
      (∀ t : ℝ, μ₀ (r t) w₁ =
        Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • w₁) ∧
      ∀ t : ℝ, μ₀ (r t) w₂ =
        Complex.exp (((-κ * t : ℝ) : ℂ) * Complex.I) • w₂)
    (φ : Representation.IntertwiningMap (μ.comp C.subtype) (μ₀.comp C.subtype)) (n : ℤ) (v : V)
    (hv : ∀ t : ℝ, μ (r t) v =
      Complex.exp ((((κ + 2 * (n : ℝ)) * t : ℝ) : ℂ) * Complex.I) • v) :
    ∀ t : ℝ, μ₀ (r t) (φ v) =
      Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • φ v := by
  apply rotation_weight_of_pseudospherical_endpoint r μ₀ hκ hweights (φ v)
  have he := Representation.IntertwiningMap.isIntertwining
    (μ.comp C.subtype) (μ₀.comp C.subtype) φ ⟨r Real.pi, hπ⟩ v
  change φ (μ (r Real.pi) v) = μ₀ (r Real.pi) (φ v) at he
  rw [hv, map_smul, endpoint_character_add_two] at he
  exact he.symm

end Langlands.RealCoveringGroups
