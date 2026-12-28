import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FiniteQuotientSpectrum
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.PencilEigenform
import LanglandsLean.RepresentationTheory.HarishChandra.Asymptotics.LowerRayLimit

/-! # Comparison of ordinary exponents on a face -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {U : Submodule ℂ V} {L : Submodule ℂ W}
  [Module.Finite ℂ (V ⧸ U)] [Module.Finite ℂ (W ⧸ L)]
  {A B : End ℂ V} {C D : End ℂ W}

/-- Lower ray comparison for positive perturbations gives the
corresponding comparison for the original grading.

Blueprint: harish_chandra.boundary_exponent
-/
theorem boundary_exponent
    (hAB : ∀ v, A (B v) = B (A v)) (hCD : ∀ w, C (D w) = D (C w))
    (hA : ∀ v ∈ U, A v ∈ U) (hB : ∀ v ∈ U, B v ∈ U)
    (hC : ∀ v ∈ L, C v ∈ L) (hD : ∀ v ∈ L, D v ∈ L)
    (h : ∀ t : ℝ, 0 < t → ∀ χ : ℂ,
      ∀ f : Dual ℂ V, f ≠ 0 → (∀ v ∈ U, f v = 0) →
      (∀ v, f ((A + (t : ℂ) • B) v) = χ • f v) →
      ∃ r : ℝ, 0 ≤ r ∧ ∃ g : Dual ℂ W, g ≠ 0 ∧ (∀ w ∈ L, g w = 0) ∧
        ∀ w, g ((C + (t : ℂ) • D) w) = (χ - r) • g w)
    {χ : ℂ} (f : Dual ℂ V) (hf : f ≠ 0) (hu : ∀ v ∈ U, f v = 0)
    (he : ∀ v, f (A v) = χ • f v) :
    ∃ r : ℝ, 0 ≤ r ∧ ∃ g : Dual ℂ W, g ≠ 0 ∧ (∀ w ∈ L, g w = 0) ∧
      ∀ w, g (C w) = (χ - r) • g w := by
  obtain ⟨μ,δ,a,ha,hu',hμ,hδ,he'⟩ :=
    pencil_eigenform hAB hA hB (t := 0) (χ := χ) hf hu (by simpa using he)
  simp only [zero_mul, add_zero] at he'
  subst μ
  let S := {z : ℂ × ℂ | ∃ g : Dual ℂ W, g ≠ 0 ∧ (∀ w ∈ L, g w = 0) ∧
    (∀ w, g (C w) = z.1 • g w) ∧ ∀ w, g (D w) = z.2 • g w}
  have hS : S.Finite := by
    refine ((finite_ordinary_weights hC).prod (finite_ordinary_weights hD)).subset ?_
    rintro z ⟨g,hg,hl,h₁,h₂⟩
    exact ⟨⟨g,hg,hl,h₁⟩,g,hg,hl,h₂⟩
  have hs (t : ℝ) (ht : 0 < t) : ∃ z ∈ S, ∃ r : ℝ, 0 ≤ r ∧
      z.1 + t * z.2 = χ + t * δ - r := by
    obtain ⟨r,hr,g,hg,hl,he⟩ := h t ht (χ + t * δ) a ha hu' (fun v ↦ by
      rw [LinearMap.add_apply, LinearMap.smul_apply,map_add,map_smul,hμ,hδ,add_smul,smul_smul])
    obtain ⟨μ,η,k,hk,hk',h₁,h₂,h₃⟩ := pencil_eigenform hCD hC hD hg hl he
    exact ⟨(μ,η),⟨k,hk,hk',h₁,h₂⟩,r,hr,h₃⟩
  obtain ⟨z,⟨g,hg,hl,hg',_⟩,r,hr,he⟩ := lower_ray_limit hS hs
  exact ⟨r,hr,g,hg,hl,by rwa [he] at hg'⟩

end Langlands.HarishChandra.Jacquet
