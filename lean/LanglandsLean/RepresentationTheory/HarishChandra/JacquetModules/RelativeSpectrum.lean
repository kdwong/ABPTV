import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.AffineSpectrum
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.SubmoduleLieGeneration
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetTorsion
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.PowersMorphism
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPolynomial

/-! # Relative ordinary exponents and torsion functionals -/

noncomputable section

open Module Polynomial Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V u : Type*} [AddCommGroup V] [Module ℂ V]
  [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  {σ : ℂ → u →ₗ⁅ℂ⁆ End ℂ V} {A : ℂ → End ℂ V}
  {R : Set u} {S : Finset ℝ}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Test relative eigenforms at ordinary depth one away from the special point.

Blueprint: harish_chandra.relative_spectrum
-/
theorem relative_spectrum
    (hg : IsFinitelyGeneratedLieAction (σ 0))
    (hσ : ∀ Y z, σ z Y = σ 0 Y + z • (σ 1 Y - σ 0 Y))
    (hA : ∀ z, A z = A 0 + z • (A 1 - A 0))
    (hr : Submodule.span ℂ R = ⊤)
    (h : ∀ Y ∈ R, ∃ t ∈ S, ∀ z v, A z (σ z Y v) - σ z Y (A z v) = (t : ℂ) • σ z Y v)
    {ε : ℝ} (hS : ∀ t ∈ S, ε ≤ t) (he : 0 < ε)
    {B : ℂ → End ℂ V} (hB : ∀ z, B z = B 0 + z • (B 1 - B 0))
    {R' : Set u} {S' : Finset ℝ} (hr' : Submodule.span ℂ R' = ⊤)
    (h' : ∀ Y ∈ R', ∃ t ∈ S', ∀ z v, B z (σ z Y v) - σ z Y (B z v) = (t : ℂ) • σ z Y v)
    (hS' : ∀ t ∈ S', 0 ≤ t)
    {ι : Type*} [Countable ι] (a b : ι → ℂ) {χ : ℂ} (ha : ∀ i (t : ℝ), 0 ≤ t → χ - t ≠ a i)
    {D : Set ℂ} (hD : ¬D.Countable) (hfin : ∀ z ∈ D, IsFinitelyGeneratedLieAction (σ z))
    (U : Submodule ℂ V)
    (hs : ∀ z X, U ≤ U.comap (σ z X)) (h₁ : ∀ z, U ≤ U.comap (A z))
    (h₂ : ∀ z, U ≤ U.comap (B z))
    (ho : ∀ z ∈ D, ∀ (μ : ℂ) (f : Dual ℂ V), (∃ v ∈ U, f v ≠ 0) →
      (∀ Y, ∀ v ∈ U, f (σ z Y v) = 0) →
      (∀ v ∈ U, f (B z v) = μ • f v) → ∃ i, μ = a i + z * b i) :
    ∀ f ∈ torsion (Set.range (σ 0)), ∃ p : Polynomial ℂ,
      (∀ t : ℝ, 0 ≤ t → p.eval (χ - t) ≠ 0) ∧ ∀ v ∈ U, f (aeval (B 0) p v) = 0 := by
  choose τ hτ using fun z ↦ lie_restriction U (hs z)
  let C (z) := (A z).restrict (h₁ z)
  let F (z) := (B z).restrict (h₂ z)
  have hi (z Y) (v : U) : U.subtype (τ z Y v) = σ z Y (U.subtype v) := hτ z Y v
  have hgen (z) (hz : IsFinitelyGeneratedLieAction (σ z)) :
      IsFinitelyGeneratedLieAction (τ z) :=
    lie_generation_of_embedding hz U.subtype U.subtype_injective (hi z)
  have hτa (Y z) : τ z Y = τ 0 Y + z • (τ 1 Y - τ 0 Y) := by
    apply LinearMap.ext
    intro v
    apply U.subtype_injective
    rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,map_add,map_smul,map_sub,
      hi,hi,hi]
    exact LinearMap.congr_fun (hσ Y z) (U.subtype v)
  have hC (z) : C z = C 0 + z • (C 1 - C 0) :=
    LinearMap.ext fun v ↦ Subtype.ext (LinearMap.congr_fun (hA z) v.val)
  have hF (z) : F z = F 0 + z • (F 1 - F 0) :=
    LinearMap.ext fun v ↦ Subtype.ext (LinearMap.congr_fun (hB z) v.val)
  have hiC (z) (v : U) : U.subtype (C z v) = A z (U.subtype v) := rfl
  have hiF (z) (v : U) : U.subtype (F z v) = B z (U.subtype v) := rfl
  have hR : ∀ Y ∈ R, ∃ t ∈ S, ∀ z v, C z (τ z Y v) - τ z Y (C z v) =
      (t : ℂ) • τ z Y v := by
    intro Y hY
    obtain ⟨t,ht,ht'⟩ := h Y hY
    refine ⟨t,ht,fun z v ↦ U.subtype_injective ?_⟩
    rw [map_sub,map_smul,hiC,hi,hi,hiC,ht']
  have hR' : ∀ Y ∈ R', ∃ t ∈ S', ∀ z v, F z (τ z Y v) - τ z Y (F z v) =
      (t : ℂ) • τ z Y v := by
    intro Y hY
    obtain ⟨t,ht,ht'⟩ := h' Y hY
    refine ⟨t,ht,fun z v ↦ U.subtype_injective ?_⟩
    rw [map_sub,map_smul,hiF,hi,hi,hiF,ht']
  have hx : ∀ z ∈ D, ∀ (μ : ℂ) (g : Dual ℂ U), g ≠ 0 →
      (∀ v ∈ power (Set.range (τ z)) 1, g v = 0) →
      (∀ v, g (F z v) = μ • g v) → ∃ i, μ = a i + z * b i := by
    intro z hz μ g hg₀ hn hb
    obtain ⟨f,hf⟩ := g.exists_extend
    have heq (v : U) : f (U.subtype v) = g v := LinearMap.congr_fun hf v
    apply ho z hz μ f
    · by_contra! hzero
      exact hg₀ (LinearMap.ext fun v ↦ (heq v).symm.trans (hzero _ v.property))
    · intro Y v hv
      change f (σ z Y (U.subtype ⟨v,hv⟩)) = 0
      rw [← hi,heq]
      exact hn _ (apply_mem (Set.mem_range_self Y) (n := 0) (by rw [power]; trivial))
    · intro v hv
      change f (U.subtype (F z ⟨v,hv⟩)) = μ • f (U.subtype ⟨v,hv⟩)
      rw [heq,heq,hb]
  intro f hf
  obtain ⟨j,hj⟩ := mem_torsion.mp hf
  obtain ⟨p,hp,hp'⟩ := affine_spectrum (hgen 0 hg) hτa hC hr hR hS he hF hr' hR' hS'
    a b ha hD (fun z hz ↦ hgen z (hfin z hz)) hx j
  refine ⟨p,hp,fun v hv ↦ hj _ ?_⟩
  apply map_power_range_le (hi 0) j
  exact ⟨_,hp' ⟨v,hv⟩,polynomial_intertwine (hiF 0) p ⟨v,hv⟩⟩

end Langlands.HarishChandra.Jacquet
