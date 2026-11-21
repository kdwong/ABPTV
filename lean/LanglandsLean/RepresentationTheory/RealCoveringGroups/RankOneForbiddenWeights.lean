import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneAbsoluteMultiplicityScalars
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Vanishing of the forbidden absolute-weight multiplicities

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
The full Cartan multiplicity space and its actual absolute-weight
subrepresentations are retained. Meromorphic equality is interpreted
after evaluation, on punctured neighborhoods of all parameters.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

private theorem endpoint_character_eq_iff (k κ : ℝ) :
    Complex.exp ((((k * Real.pi) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((((κ * Real.pi) : ℝ) : ℂ) * Complex.I) ↔
        ∃ n : ℤ, k = κ + 2 * (n : ℝ) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hi := congrArg Complex.im hn
    norm_num [Complex.mul_re, Complex.mul_im] at hi
    nlinarith [Real.pi_pos]
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    ring

private theorem eigenvector_eq_zero_of_two_weights
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (L : Module.End ℂ W) (a b c : ℂ) (ha : c ≠ a) (hb : c ≠ b)
    (w w₁ w₂ : W) (he : w = w₁ + w₂)
    (h₁ : L w₁ = a • w₁) (h₂ : L w₂ = b • w₂) (hw : L w = c • w) : w = 0 := by
  have hp : L (L w) - (a + b) • L w + (a * b) • w = 0 := by
    rw [he, map_add, h₁, h₂, map_add, map_smul, map_smul, h₁, h₂]
    module
  rw [hw, map_smul, hw] at hp
  have hz : ((c - a) * (c - b)) • w = 0 := by
    calc
      ((c - a) * (c - b)) • w =
          c • (c • w) - (a + b) • (c • w) + (a * b) • w := by module
      _ = 0 := hp
  exact (smul_eq_zero.mp hz).resolve_left (mul_ne_zero (sub_ne_zero.mpr ha)
    (sub_ne_zero.mpr hb))

set_option backward.isDefEq.respectTransparency false in
/-- Vanishing of the forbidden absolute-weight multiplicities.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem intertwiner_rotationWeight_eq_zero_of_forbidden_weight
    {K V W : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (C : Subgroup K) (r : ℝ → K) (hπ : r Real.pi ∈ C)
    (μ : Representation ℂ K V) (μ₀ : Representation ℂ K W) (κ k : ℝ)
    (hweights : ∀ w : W, ∃ w₁ w₂ : W, w = w₁ + w₂ ∧
      (∀ t : ℝ, μ₀ (r t) w₁ =
        Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • w₁) ∧
      ∀ t : ℝ, μ₀ (r t) w₂ =
        Complex.exp (((-κ * t : ℝ) : ℂ) * Complex.I) • w₂)
    (hplus : ¬ ∃ n : ℤ, k = κ + 2 * (n : ℝ))
    (hminus : ¬ ∃ n : ℤ, k = -κ + 2 * (n : ℝ))
    (φ : Representation.IntertwiningMap (μ.comp C.subtype) (μ₀.comp C.subtype))
    (v : V) (hv : v ∈ rotationWeightSpace μ r k) : φ v = 0 := by
  obtain ⟨w₁, w₂, he, h₁, h₂⟩ := hweights (φ v)
  apply eigenvector_eq_zero_of_two_weights (μ₀ (r Real.pi))
    (Complex.exp ((((κ * Real.pi) : ℝ) : ℂ) * Complex.I))
    (Complex.exp ((((-κ * Real.pi) : ℝ) : ℂ) * Complex.I))
    (Complex.exp ((((k * Real.pi) : ℝ) : ℂ) * Complex.I))
      (fun h ↦ hplus ((endpoint_character_eq_iff k κ).mp h))
      (fun h ↦ hminus ((endpoint_character_eq_iff k (-κ)).mp h))
        (φ v) w₁ w₂ he (h₁ Real.pi) (h₂ Real.pi)
  have h := φ.isIntertwining (μ.comp C.subtype) (μ₀.comp C.subtype) ⟨r Real.pi, hπ⟩ v
  change φ (μ (r Real.pi) v) = μ₀ (r Real.pi) (φ v) at h
  rw [(mem_rotationWeightSpace μ r k v).mp hv Real.pi, map_smul] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- Vanishing of the forbidden absolute-weight multiplicities.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem subsingleton_absoluteRotationMultiplicity_of_forbidden_weight
    {K V W : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (C : Subgroup K) [Finite C] (r : ℝ → K) (hπ : r Real.pi ∈ C)
    (hconj : ∀ m : C,
      (∀ t : ℝ, r t * (m : K) = (m : K) * r t) ∨
      (∀ t : ℝ, r t * (m : K) = (m : K) * r (-t)))
    (μ : Representation ℂ K V) (μ₀ : Representation ℂ K W) (κ k : ℝ)
    (hweights : ∀ w : W, ∃ w₁ w₂ : W, w = w₁ + w₂ ∧
      (∀ t : ℝ, μ₀ (r t) w₁ =
        Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • w₁) ∧
      ∀ t : ℝ, μ₀ (r t) w₂ =
        Complex.exp (((-κ * t : ℝ) : ℂ) * Complex.I) • w₂)
    (hplus : ¬ ∃ n : ℤ, k = κ + 2 * (n : ℝ))
    (hminus : ¬ ∃ n : ℤ, k = -κ + 2 * (n : ℝ)) :
    let S := absoluteRotationWeightSubrepresentation C μ r hconj k
    Subsingleton (Representation.IntertwiningMap S.toRepresentation (μ₀.comp C.subtype)) := by
  intro S
  have hp : ¬ ∃ n : ℤ, -k = κ + 2 * (n : ℝ) := by
    rintro ⟨n, hn⟩
    apply hminus
    refine ⟨-n, ?_⟩
    push_cast
    linarith
  have hm : ¬ ∃ n : ℤ, -k = -κ + 2 * (n : ℝ) := by
    rintro ⟨n, hn⟩
    apply hplus
    refine ⟨-n, ?_⟩
    push_cast
    linarith
  have hzero (φ : Representation.IntertwiningMap S.toRepresentation (μ₀.comp C.subtype)) :
      φ = 0 := by
    obtain ⟨Φ, hΦ⟩ := exists_intertwiningMap_extension (μ.comp C.subtype)
      (μ₀.comp C.subtype) S φ
    ext v
    change φ v = 0
    rw [← hΦ v]
    obtain ⟨v₁, h₁, v₂, h₂, he⟩ := Submodule.mem_sup.mp v.property
    have hz₁ := intertwiner_rotationWeight_eq_zero_of_forbidden_weight
      C r hπ μ μ₀ κ k hweights hplus hminus Φ v₁ h₁
    have hz₂ := intertwiner_rotationWeight_eq_zero_of_forbidden_weight
      C r hπ μ μ₀ κ (-k) hweights hp hm Φ v₂ h₂
    rw [← he, map_add, hz₁, hz₂, add_zero]
  exact ⟨fun φ ψ ↦ (hzero φ).trans (hzero ψ).symm⟩

end Langlands.RealCoveringGroups
