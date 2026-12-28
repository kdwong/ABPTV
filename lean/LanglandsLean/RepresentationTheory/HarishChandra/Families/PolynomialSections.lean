import LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericAlong

/-! # Operators preserving sections with coefficients in a function algebra -/

noncomputable section

open Module

namespace Langlands.HarishChandra

variable {Ω V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The image of a section with coefficients in the function algebra
has coefficients in the same algebra.

Blueprint: harish_chandra.polynomial_sections
-/
def PreservesSections (R : Subalgebra ℂ (Ω → ℂ)) (A : Ω → End ℂ V) : Prop :=
  ∀ v : Ω → V, (∀ f : Dual ℂ V, (fun z ↦ f (v z)) ∈ R) →
    ∀ f : Dual ℂ V, (fun z ↦ f (A z (v z))) ∈ R

variable {A B : Ω → End ℂ V} {R : Subalgebra ℂ (Ω → ℂ)}

namespace PreservesSections

/-- Constant operators preserve all sections.

Blueprint: harish_chandra.polynomial_sections
-/
theorem const (T : End ℂ V) : PreservesSections R (fun _ ↦ T) :=
  fun _ hv f ↦ hv (f.comp T)

/-- Apply the operator family to constant sections.

Blueprint: harish_chandra.polynomial_sections
-/
theorem coefficients (h : PreservesSections R A) (v : V) (f : Dual ℂ V) :
    (fun z ↦ f (A z v)) ∈ R :=
  h (fun _ ↦ v) (fun g ↦ R.algebraMap_mem (g v)) f

/-- Addition preserves the condition on coefficients.

Blueprint: harish_chandra.polynomial_sections
-/
theorem add (h : PreservesSections R A) (k : PreservesSections R B) :
    PreservesSections R (fun z ↦ A z + B z) := by
  intro v hv f
  simp only [LinearMap.add_apply,map_add]
  exact R.add_mem (h v hv f) (k v hv f)

/-- Multiplication by a scalar preserves the condition.

Blueprint: harish_chandra.polynomial_sections
-/
theorem smul (h : PreservesSections R A) (c : ℂ) :
    PreservesSections R (fun z ↦ c • A z) := by
  intro v hv f
  simp only [LinearMap.smul_apply,map_smul,smul_eq_mul]
  exact R.mul_mem (R.algebraMap_mem c) (h v hv f)

/-- Composition preserves the condition.

Blueprint: harish_chandra.polynomial_sections
-/
theorem mul (h : PreservesSections R A) (k : PreservesSections R B) :
    PreservesSections R (fun z ↦ A z * B z) :=
  fun v hv f ↦ h (fun z ↦ B z (v z)) (k v hv) f

end PreservesSections

end Langlands.HarishChandra
