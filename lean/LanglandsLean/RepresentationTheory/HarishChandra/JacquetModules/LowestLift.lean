import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.LowestPolynomials
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.LowestExponent
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetLifting

/-! # Lifting an ordinary eigenvector at the bottom of a ray -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {A : End ℂ V} {N : Set (End ℂ V)} {χ : ℂ} {S : Finset ℝ}
  (ha : ∀ n, power N n ≤ (power N n).comap A)

include ha

/-- A lowest eigenvector lifts even when the ordinary action at
that exponent is not semisimple.

Blueprint: harish_chandra.lowest_lift
-/
theorem lift_eigenvector {v : V} (hv : A v - χ • v ∈ power N 1)
    (p : ℕ → Polynomial ℂ) (hp : ∀ n, (p n).eval χ = 1)
    (hk : ∀ n x, x ∈ power N 1 → aeval A (p n) x ∈ power N n) :
    ∃ z ∈ weightSpace ha χ, component N 1 z = (power N 1).mkQ v := by
  have ht (n) : aeval A (p n) v - v ∈ power N 1 := by
    simpa only [hp,one_smul] using polynomial_residue
      (A := A) (S := power N 1) (fun _ h ↦ ha 1 h) hv (p n)
  let z : completion N :=
    ⟨fun n ↦ (power N n).mkQ (aeval A (p n) v), by
      intro i j hij
      rw [Submodule.factor_mk]
      apply (Submodule.Quotient.eq _).mpr
      have h₁ := antitone N hij (hk j _ (ht i))
      have h₂ := hk i _ (ht j)
      have he : aeval A (p j) (aeval A (p i) v) = aeval A (p i) (aeval A (p j) v) := by
        rw [← End.mul_apply,← End.mul_apply,← map_mul,← map_mul,mul_comm]
      rw [map_sub,he] at h₁
      rw [map_sub] at h₂
      simpa only [sub_sub_sub_cancel_left] using (power N i).sub_mem h₂ h₁⟩
  refine ⟨z,(mem_weightSpace ha _).mpr ?_,(Submodule.Quotient.eq _).mpr (ht 1)⟩
  intro n w hw
  have he : w - aeval A (p n) v ∈ power N n := (Submodule.Quotient.eq _).mp hw
  have h₁ : A (w - aeval A (p n) v) ∈ power N n := ha n he
  have h₂ := hk n _ hv
  rw [map_sub,polynomial_intertwine (A := A) (B := A) (T := A)
    (fun _ ↦ rfl) (p n) v] at h₁
  rw [map_sub,map_smul] at h₂
  have h₃ := (power N n).smul_mem χ he
  rw [smul_sub] at h₃
  have h₄ := (power N n).sub_mem ((power N n).add_mem h₁ h₂) h₃
  simpa only [sub_add_sub_cancel,sub_sub_sub_cancel_right] using h₄

/-- One ordinary eigenform suffices to obtain a nonzero weight
vector of the completion somewhere on the same lower ray.

Blueprint: harish_chandra.lowest_lift
-/
theorem lower_weight_of_eigenform
    (hN : ∀ Y ∈ N, ∃ c ∈ S, ∀ v, A (Y v) - Y (A v) = (c : ℂ) • Y v)
    (hS : ∀ c ∈ S, 0 < c)
    (hp : ∃ p : Polynomial ℂ, p ≠ 0 ∧ ∀ v, aeval A p v ∈ power N 1)
    (f : Dual ℂ V) (hf : f ≠ 0) (hu : ∀ v ∈ power N 1, f v = 0)
    (he : ∀ v, f (A v) = χ • f v) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ z ∈ weightSpace ha (χ - t), z ≠ 0 := by
  obtain ⟨t,ht,v,p,hv,hw,hp',hl⟩ := lowest_exponent hp f hf hu he
  obtain ⟨b,hb,hk⟩ := lowest_normalized hN hS p hl hp'
  obtain ⟨z,hz,he⟩ := lift_eigenvector ha hw b hb hk
  refine ⟨t,ht,z,hz,fun h ↦ hv ?_⟩
  rw [h,map_zero] at he
  exact (Submodule.Quotient.mk_eq_zero _).mp he.symm

end Langlands.HarishChandra.Jacquet
