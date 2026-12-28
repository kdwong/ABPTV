import LanglandsLean.RepresentationTheory.HarishChandra.Families.PolynomialVectors
import LanglandsLean.RepresentationTheory.HarishChandra.Families.RegularSpan
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteProjection

/-! # Linear forms on polynomial sections and their compact translates -/

noncomputable section

open Module Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra

variable {K V M : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M]
  {ρ : Representation ℂ K V} {g : (ℂ → V) →ₗ[ℂ] M}
  {R : Submodule ℂ M} {T : End ℂ M} {F : Submodule ℂ M}

/-- Regularity after every compact translation.

Blueprint: harish_chandra.regular_sections
-/
def regularSections (ρ : Representation ℂ K V) (g : (ℂ → V) →ₗ[ℂ] M)
    (R : Submodule ℂ M) : Submodule ℂ (ℂ → V) where
  carrier := {x | x ∈ polynomialVectors V ∧ ∀ k, g (fun t ↦ ρ k (x t)) ∈ R}
  zero_mem' := ⟨Submodule.zero_mem _,fun k ↦ by
    rw [show (fun t ↦ ρ k ((0 : ℂ → V) t)) = 0 from funext fun _ ↦ map_zero _,map_zero]
    exact R.zero_mem⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    refine ⟨Submodule.add_mem _ hx hy,fun k ↦ ?_⟩
    rw [show (fun t ↦ ρ k ((x+y) t)) = (fun t ↦ ρ k (x t)) + (fun t ↦ ρ k (y t))
      from funext fun _ ↦ map_add _ _ _,map_add]
    exact R.add_mem (hx' k) (hy' k)
  smul_mem' := by
    rintro c x ⟨hx,hx'⟩
    refine ⟨Submodule.smul_mem _ _ hx,fun k ↦ ?_⟩
    rw [show (fun t ↦ ρ k ((c • x) t)) = c • (fun t ↦ ρ k (x t))
      from funext fun _ ↦ map_smul _ _ _,map_smul]
    exact R.smul_mem _ (hx' k)

namespace regularSections

variable {x : ℂ → V}

/-- Membership by compact translation.

Blueprint: harish_chandra.regular_sections
-/
theorem mem : x ∈ regularSections ρ g R ↔ x ∈ polynomialVectors V ∧
    ∀ k, g (fun t ↦ ρ k (x t)) ∈ R := Iff.rfl

/-- The compact group acts by translation on sections.

Blueprint: harish_chandra.regular_sections
-/
theorem translate (hx : x ∈ regularSections ρ g R) (k : K) :
    (fun t ↦ ρ k (x t)) ∈ regularSections ρ g R := by
  refine ⟨polynomialVectors.post (ρ k) hx.1,fun l ↦ ?_⟩
  simpa only [map_mul,End.mul_apply] using hx.2 (l*k)

/-- Multiplication by the parameter preserves regularity.

Blueprint: harish_chandra.regular_sections
-/
theorem parameter (hg : ∀ x : ℂ → V, g (fun t ↦ t • x t) = T (g x))
    (hx : x ∈ regularSections ρ g (regularSpan T F)) :
    (fun t ↦ t • x t) ∈ regularSections ρ g (regularSpan T F) := by
  refine ⟨polynomialVectors.parameter hx.1,fun k ↦ ?_⟩
  simp only [map_smul]
  rw [hg (fun t ↦ ρ k (x t))]
  exact regularSpan.stable (Submodule.mem_map_of_mem (hx.2 k))

/-- Compact representation on possible constant terms.

Blueprint: harish_chandra.regular_sections
-/
def values (ρ : Representation ℂ K V) (g : (ℂ → V) →ₗ[ℂ] M)
    (R : Submodule ℂ M) : Subrepresentation ρ where
  toSubmodule := (regularSections ρ g R).map (LinearMap.proj 0)
  apply_mem_toSubmodule := by
    rintro k _ ⟨x,hx,rfl⟩
    exact ⟨_,translate hx k,rfl⟩

/-- Description of the constant terms.

Blueprint: harish_chandra.regular_sections
-/
theorem mem_values {v : V} :
    v ∈ values ρ g R ↔ ∃ x ∈ regularSections ρ g R, x 0 = v := Iff.rfl

/-- A constant term admits a section with regular value before translation.

Blueprint: harish_chandra.regular_sections
-/
theorem lifted {v : V} (hv : v ∈ values ρ g R) :
    ∃ x ∈ regularSections ρ g R, x 0 = v ∧ g x ∈ R := by
  obtain ⟨x,hx,hv'⟩ := mem_values.mp hv
  exact ⟨x,hx,hv',by simpa only [map_one,End.one_apply] using hx.2 1⟩

end regularSections

end Langlands.HarishChandra
