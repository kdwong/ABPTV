import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.OrbitalDifferential
import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.OrbitDenominator

/-! # A denominator for a whole compact orbit -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Orbit

variable {K : Type*} [Group K] {G : ComplexAffineGroup K}
  {A : Subalgebra ℂ (K → ℂ)} (ha : ∀ f ∈ A, G.Regular f)
  {p : Ideal A} (hp : p ∈ minimalPrimes A)

include ha hp

/-- A common denominator for every right translate.

Blueprint: harish_chandra.orbit_denominator
-/
theorem translate_denominator {f : K → ℂ} (hf : G.Regular f)
    (he : ∀ x y : K, (∀ a ∈ A, a x = a y) → ∀ k, f (x*k) = f (y*k)) :
    ∃ d : A, d ∉ p ∧ ∀ k, d.val * (fun x ↦ f (x*k)) ∈ A := by
  classical
  have hr : f ∈ regularFunctions G ℂ := by
    exact scalar_regular hf
  obtain ⟨S,hS,hs⟩ := (regularFunctions.translate hr).1
  let T := Set.range fun k x ↦ f (x*k)
  have hle : Submodule.span ℂ T ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact hs k
  have ht : Module.Finite ℂ (Submodule.span ℂ T) :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  obtain ⟨s,hs',hsp⟩ := (Submodule.fg_span_iff_fg_span_finset_subset T).mp
    (Module.Finite.iff_fg.mp ht)
  have hh (g) (hg : g ∈ s) : G.Regular g ∧
      ∀ x y, (∀ a ∈ A, a x = a y) → g x = g y := by
    obtain ⟨k,rfl⟩ := hs' hg
    refine ⟨?_,fun x y h ↦ he x y h k⟩
    exact (regularFunctions.right hr k).2 LinearMap.id
  obtain ⟨d,hd,h₀⟩ := finite_denominator ha hp s hh
  rw [← hsp] at h₀
  exact ⟨d,hd,fun k ↦ h₀ _ (Submodule.subset_span (Set.mem_range_self k))⟩

end Langlands.HarishChandra.Orbit
