import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.LowestLift
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.EigenformPolynomial

/-! # Lower rays of ordinary and completed exponents -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {A : End ℂ V} {N : Set (End ℂ V)} {χ : ℂ} {S : Finset ℝ}
  (ha : ∀ n, power N n ≤ (power N n).comap A)
  (hN : ∀ Y ∈ N, ∃ c ∈ S, ∀ v, A (Y v) - Y (A v) = (c : ℂ) • Y v)
  (hS : ∀ c ∈ S, 0 < c)
  (hp : ∃ p : Polynomial ℂ, p ≠ 0 ∧ ∀ v, aeval A p v ∈ power N 1)

include hN hS hp

/-- An occurring weight in the completion implies an ordinary
eigenform somewhere on the same lower ray.

Blueprint: harish_chandra.completion_exponents
-/
theorem eigenform_of_weight {z : completion N} (hz : z ∈ weightSpace ha χ)
    (hne : z ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ f : Dual ℂ V, f ≠ 0 ∧ (∀ v ∈ power N 1, f v = 0) ∧
      ∀ v, f (A v) = (χ - t) • f v := by
  by_contra hn
  have he (t : ℝ) (ht : 0 ≤ t) (f : Dual ℂ V) (hf : ∀ v ∈ power N 1, f v = 0)
      (hw : ∀ v, f (A v) = (χ - t) • f v) : f = 0 := by
    by_contra hf'
    exact hn ⟨t,ht,f,hf',hf,hw⟩
  obtain ⟨p,hn',hb⟩ := polynomial_of_no_eigenform (U := power N 1) (A := A) (fun _ h ↦ ha 1 h) hp he
  apply hne
  refine ext fun n ↦ ?_
  obtain ⟨b,hb',hk⟩ := extremal_polynomials (q := (0 : V →ₗ[ℂ] ℂ))
    (χ := χ) hN hS (fun v ↦ (smul_zero _).symm) p hn' (fun v _ ↦ hb v) n
  obtain ⟨v,hv⟩ := (power N n).mkQ_surjective (component N n z)
  have h₁ := (mem_weightSpace ha z).mp hz n v hv
  have h₂ := ((power N n).sub_mem_iff_right (hk v rfl)).mp
    (polynomial_residue (A := A) (S := power N n) (fun _ h ↦ ha n h) h₁ b)
  have h₃ : b.eval χ ≠ 0 := by simpa only [Complex.ofReal_zero,sub_zero] using hb' 0 le_rfl
  rw [← hv,map_zero]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  simpa only [inv_smul_smul₀ h₃] using (power N n).smul_mem (b.eval χ)⁻¹ h₂

include ha in
/-- The lower ray meets the ordinary spectrum if and only if it
meets the spectrum of the completion. No generalized eigenspace
decomposition of the entire completion is needed.

Blueprint: harish_chandra.completion_exponents
-/
theorem ray_iff_completion :
    (∃ t : ℝ, 0 ≤ t ∧ ∃ f : Dual ℂ V, f ≠ 0 ∧ (∀ v ∈ power N 1, f v = 0) ∧
      ∀ v, f (A v) = (χ - t) • f v) ↔
    ∃ t : ℝ, 0 ≤ t ∧ ∃ z ∈ weightSpace ha (χ - t), z ≠ 0 := by
  constructor
  · rintro ⟨t,ht,f,hf,hu,he⟩
    obtain ⟨s,hs,z,hz,hz'⟩ := lower_weight_of_eigenform ha hN hS hp f hf hu he
    refine ⟨t+s,add_nonneg ht hs,z,?_,hz'⟩
    rwa [Complex.ofReal_add,← sub_sub]
  · rintro ⟨t,ht,z,hz,hz'⟩
    obtain ⟨s,hs,f,hf,hu,he⟩ := eigenform_of_weight ha hN hS hp hz hz'
    refine ⟨t+s,add_nonneg ht hs,f,hf,hu,?_⟩
    rwa [Complex.ofReal_add,← sub_sub]

end Langlands.HarishChandra.Jacquet
