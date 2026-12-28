import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PositivePart
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.SelectEigenspace

/-! # Relative weights on a real arrangement -/

noncomputable section

open Module LieAlgebra

namespace Langlands.HarishChandra.Parabolic

variable {V I g : Type*} [AddCommGroup V] [Module ℝ V] [LieRing g] [LieAlgebra ℂ g]
  {D : V →ₗ[ℝ] g} {γ : I → Dual ℝ V}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Every simultaneous adjoint weight is zero or lies on a given real line.

Blueprint: harish_chandra.relative_weights
-/
def HasRelativeWeights (D : V →ₗ[ℝ] g) (γ : I → Dual ℝ V) : Prop :=
  ⊤ ≤ Submodule.span ℂ {X : g | ∃ f : Dual ℝ V,
    (f = 0 ∨ ∃ i, ∃ c : ℝ, c ≠ 0 ∧ f = c • γ i) ∧ ∀ v, ⁅D v,X⁆ = (f v : ℂ) • X}

namespace HasRelativeWeights

variable (h : HasRelativeWeights D γ)
include h

/-- Every member of the family has real spectrum and is diagonalizable.

Blueprint: harish_chandra.relative_eigenspaces
-/
theorem real_spectrum (v : V) :
    ⊤ ≤ Submodule.span ℂ {X : g | ∃ r : ℝ, ⁅D v,X⁆ = (r : ℂ) • X} := by
  exact le_trans h (Submodule.span_mono fun _ ⟨f,_,he⟩ ↦ ⟨f v,he v⟩)

/-- Test a single eigenspace on the simultaneous weight vectors.

Blueprint: harish_chandra.relative_eigenspaces
-/
theorem eigenspace_le (v : V) (r : ℝ) (U : Submodule ℂ g)
    (hu : ∀ X (f : Dual ℝ V), (f = 0 ∨ ∃ i, ∃ c : ℝ, c ≠ 0 ∧ f = c • γ i) →
      (∀ v, ⁅D v,X⁆ = (f v : ℂ) • X) → f v = r → X ∈ U) :
    (ad ℂ g (D v)).eigenspace (r : ℂ) ≤ U := by
  let P (X : g) (z : ℂ) := ∃ f : Dual ℝ V,
    (f = 0 ∨ ∃ i, ∃ c : ℝ, c ≠ 0 ∧ f = c • γ i) ∧
    (∀ w, ⁅D w,X⁆ = (f w : ℂ) • X) ∧ (f v : ℂ) = z
  refine select_eigenspace _ P (le_trans h (Submodule.span_mono ?_)) _ U ?_
  · rintro X ⟨f,hf,he⟩
    exact ⟨f v,⟨f,hf,he,rfl⟩,he v⟩
  rintro X ⟨f,hf,he,hr⟩ _
  exact hu X f hf he (Complex.ofReal_injective hr)

/-- Test containment of the positive subspace on simultaneous weight vectors.

Blueprint: harish_chandra.relative_eigenspaces
-/
theorem positive_le (v : V) (U : Submodule ℂ g)
    (hu : ∀ X (f : Dual ℝ V), (f = 0 ∨ ∃ i, ∃ c : ℝ, c ≠ 0 ∧ f = c • γ i) →
      (∀ v, ⁅D v,X⁆ = (f v : ℂ) • X) → 0 < f v → X ∈ U) :
    positivePart (D v) ≤ U := by
  refine Submodule.span_le.mpr ?_
  rintro X ⟨r,hr,he⟩
  exact h.eigenspace_le v r U (fun Y f hf hy heq ↦ hu Y f hf hy (heq.symm ▸ hr))
    (End.mem_eigenspace_iff.mpr he)

/-- Test containment of the zero subspace on simultaneous weight vectors.

Blueprint: harish_chandra.relative_eigenspaces
-/
theorem centralizer_le (v : V) (U : Submodule ℂ g)
    (hu : ∀ X (f : Dual ℝ V), (f = 0 ∨ ∃ i, ∃ c : ℝ, c ≠ 0 ∧ f = c • γ i) →
      (∀ v, ⁅D v,X⁆ = (f v : ℂ) • X) → f v = 0 → X ∈ U)
    (X : g) (hx : ⁅D v,X⁆ = 0) : X ∈ U := by
  apply h.eigenspace_le v 0 U hu
  rw [Complex.ofReal_zero,End.mem_eigenspace_iff,zero_smul]
  exact hx

end HasRelativeWeights

end Langlands.HarishChandra.Parabolic
