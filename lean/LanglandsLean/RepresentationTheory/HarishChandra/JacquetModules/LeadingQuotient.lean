import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetTests
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetTorsion

/-! # Ordinary eigenforms supported on a given quotient -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V W g : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- All ordinary eigenforms on the lower ray factor through the indicated quotient.

Blueprint: harish_chandra.leading_quotient
-/
def IsLeadingQuotient (A : End ℂ V) (N : Set (End ℂ V)) (χ : ℂ) (U : Submodule ℂ V) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ f : Dual ℂ V, (∀ v ∈ power N 1, f v = 0) →
    (∀ v, f (A v) = (χ - t) • f v) → ∀ v ∈ U, f v = 0

variable {U : Submodule ℂ V} {U' : Submodule ℂ W} {χ : ℂ}

/-- Transport of the eigenform criterion by pullback.

Blueprint: harish_chandra.leading_quotient
-/
theorem IsLeadingQuotient.map {σ : g → End ℂ V} {τ : g → End ℂ W} {R : Set g}
    {T : V →ₗ[ℂ] W} {a : g} (hb : IsLeadingQuotient (σ a) (σ '' R) χ U)
    (h : ∀ X v, T (σ X v) = τ X (T v)) (hu : U' ≤ U.map T) :
    IsLeadingQuotient (τ a) (τ '' R) χ U' := by
  intro t ht f hf he w hw
  obtain ⟨v,hv,rfl⟩ := hu hw
  exact hb t ht (f.comp T) (fun _ hx ↦ hf _ (map_power h 1 hx))
    (fun x ↦ by rw [LinearMap.comp_apply,h,he,LinearMap.comp_apply]) v hv

variable {A : End ℂ V} {N : Set (End ℂ V)}

/-- A common polynomial is sufficient.

Blueprint: harish_chandra.leading_quotient
-/
theorem ExcludesRay.leading (h : ExcludesRay A N χ U) : IsLeadingQuotient A N χ U := by
  intro t ht f hf he v hv
  obtain ⟨p,hp,h₀⟩ := h
  have h₁ := hf _ (h₀ _ hv)
  rw [polynomial_weight he] at h₁
  exact (smul_eq_zero.mp h₁).resolve_left (hp t ht)

/-- The annihilator may depend on the individual torsion form.

Blueprint: harish_chandra.leading_quotient
-/
theorem leading_of_tests (hU : ∀ v ∈ U, A v ∈ U)
    (h : torsion N ≤ testSpace χ hU) : IsLeadingQuotient A N χ U := by
  intro t ht f hf he v hv
  obtain ⟨p,hp,h₀⟩ := h (show f ∈ torsion N from ⟨1,hf⟩)
  have h₁ := h₀ _ hv
  rw [polynomial_weight he] at h₁
  exact (smul_eq_zero.mp h₁).resolve_left (hp t ht)

end Langlands.HarishChandra.Jacquet
