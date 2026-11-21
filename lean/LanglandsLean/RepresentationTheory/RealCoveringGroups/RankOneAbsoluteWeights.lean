import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneEndpointWeights
import Mathlib.RepresentationTheory.Subrepresentation

/-!
# Absolute rotation weights and the compact Cartan action

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
A rotation weight space is defined by the actual one-parameter characters.
The absolute-weight space is the sum of the two opposite weight spaces.
Signed Cartan conjugation gives its subrepresentation of the actual
compact Cartan subgroup. Comparison with the differential eigenspaces
is a separate theorem.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]

/-- The vectors on which the rotation acts by the character `t ↦ exp (i k t)`.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
def rotationWeightSpace (μ : Representation ℂ K V) (r : ℝ → K) (k : ℝ) :
    Submodule ℂ V :=
  ⨅ t : ℝ, LinearMap.ker (μ (r t) -
    Complex.exp (((k * t : ℝ) : ℂ) * Complex.I) • (1 : Module.End ℂ V))

theorem mem_rotationWeightSpace (μ : Representation ℂ K V) (r : ℝ → K)
    (k : ℝ) (v : V) :
    v ∈ rotationWeightSpace μ r k ↔
      ∀ t : ℝ, μ (r t) v = Complex.exp (((k * t : ℝ) : ℂ) * Complex.I) • v := by
  simp only [rotationWeightSpace, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]

/-- The sum of the two opposite rotation weight spaces; at weight zero this counts once.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
def absoluteRotationWeightSpace (μ : Representation ℂ K V) (r : ℝ → K) (k : ℝ) :
    Submodule ℂ V := rotationWeightSpace μ r k ⊔ rotationWeightSpace μ r (-k)

@[simp] theorem absoluteRotationWeightSpace_zero (μ : Representation ℂ K V) (r : ℝ → K) :
    absoluteRotationWeightSpace μ r 0 = rotationWeightSpace μ r 0 := by
  simp [absoluteRotationWeightSpace]

theorem rotationWeightSpace_cartan_apply
    (C : Subgroup K) (μ : Representation ℂ K V) (r : ℝ → K)
    (hconj : ∀ m : C,
      (∀ t : ℝ, r t * (m : K) = (m : K) * r t) ∨
      (∀ t : ℝ, r t * (m : K) = (m : K) * r (-t)))
    (k : ℝ) (m : C) (v : V) (hv : v ∈ rotationWeightSpace μ r k) :
    μ (m : K) v ∈ absoluteRotationWeightSpace μ r k := by
  have he := (mem_rotationWeightSpace μ r k v).mp hv
  rcases hconj m with hplus | hminus
  · apply Submodule.mem_sup_left
    apply (mem_rotationWeightSpace μ r k _).mpr
    intro t
    rw [← Module.End.mul_apply, ← map_mul, hplus, map_mul, Module.End.mul_apply,
      he, map_smul]
  · apply Submodule.mem_sup_right
    apply (mem_rotationWeightSpace μ r (-k) _).mpr
    intro t
    rw [← Module.End.mul_apply, ← map_mul, hminus, map_mul, Module.End.mul_apply,
      he, map_smul]
    rw [show k * -t = -k * t by ring]

/-- The absolute-weight space is an actual subrepresentation of the compact Cartan group.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
def absoluteRotationWeightSubrepresentation
    (C : Subgroup K) (μ : Representation ℂ K V) (r : ℝ → K)
    (hconj : ∀ m : C,
      (∀ t : ℝ, r t * (m : K) = (m : K) * r t) ∨
      (∀ t : ℝ, r t * (m : K) = (m : K) * r (-t))) (k : ℝ) :
    Subrepresentation (μ.comp C.subtype) where
  toSubmodule := absoluteRotationWeightSpace μ r k
  apply_mem_toSubmodule m v hv := by
    obtain ⟨v₁, h₁, v₂, h₂, he⟩ := Submodule.mem_sup.mp hv
    rw [← he, map_add]
    apply Submodule.add_mem
    · exact rotationWeightSpace_cartan_apply C μ r hconj k m v₁ h₁
    · have h := rotationWeightSpace_cartan_apply C μ r hconj (-k) m v₂ h₂
      change μ (m : K) v₂ ∈ absoluteRotationWeightSpace μ r k
      simpa only [absoluteRotationWeightSpace, neg_neg, sup_comm] using h

theorem rotation_apply_mem_absoluteRotationWeightSpace
    (μ : Representation ℂ K V) (r : ℝ → K)
    (k t : ℝ) (v : V)
    (hv : v ∈ absoluteRotationWeightSpace μ r k) :
    μ (r t) v ∈ absoluteRotationWeightSpace μ r k := by
  obtain ⟨v₁, h₁, v₂, h₂, he⟩ := Submodule.mem_sup.mp hv
  rw [← he, map_add]
  apply Submodule.add_mem
  · rw [(mem_rotationWeightSpace μ r k v₁).mp h₁ t]
    exact Submodule.smul_mem _ _ (Submodule.mem_sup_left h₁)
  · rw [(mem_rotationWeightSpace μ r (-k) v₂).mp h₂ t]
    exact Submodule.smul_mem _ _ (Submodule.mem_sup_right h₂)

end Langlands.RealCoveringGroups
