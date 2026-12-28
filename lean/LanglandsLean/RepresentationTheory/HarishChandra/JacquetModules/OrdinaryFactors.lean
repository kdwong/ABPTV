import LanglandsLean.RepresentationTheory.HarishChandra.Families.AffineFactors
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.OrdinaryPolynomial
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Choosing affine factors of an ordinary annihilator -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {ι V : Type*} [AddCommGroup V] [Module ℂ V] {B : End ℂ V} {U : Submodule ℂ V}
  (a b : ι → ℂ) (z : ℂ)

private theorem roots_list (s : Multiset ℂ)
    (h : ∀ r ∈ s, ∃ i, r = a i + z * b i) :
    ∃ L, (s.map fun r ↦ X - C r).prod = affineFactors a b L z := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨[],by simp [affineFactors]⟩
  | cons r s ih =>
    obtain ⟨i,rfl⟩ := h r (Multiset.mem_cons_self _ _)
    obtain ⟨L,hL⟩ := ih (fun r hr ↦ h r (Multiset.mem_cons_of_mem hr))
    exact ⟨i::L,by rw [Multiset.map_cons,Multiset.prod_cons,hL]; rfl⟩

/-- The chosen list may depend on the point of the line.

Blueprint: harish_chandra.ordinary_factors
-/
theorem ordinary_factors [Module.Finite ℂ (V ⧸ U)] (hs : ∀ v ∈ U, B v ∈ U)
    (h : ∀ (μ : ℂ) (f : Dual ℂ V), f ≠ 0 → (∀ v ∈ U, f v = 0) →
      (∀ v, f (B v) = μ • f v) → ∃ i, μ = a i + z * b i) :
    ∃ L, ∀ v, aeval B (affineFactors a b L z) v ∈ U := by
  obtain ⟨p,hp,hp',he⟩ := ordinary_polynomial hs
  have hr (r) (hr : r ∈ p.roots) : ∃ i, r = a i + z * b i := by
    obtain ⟨f,hf,hu,hf'⟩ := (he r).mp ((mem_roots hp).mp hr)
    exact h r f hf hu hf'
  obtain ⟨L,hL⟩ := roots_list a b z p.roots hr
  have hd := (IsAlgClosed.splits p).eq_prod_roots
  rw [hL] at hd
  refine ⟨L,fun v ↦ ?_⟩
  have hh := hp' v
  rw [hd] at hh
  rw [map_mul,aeval_C,End.mul_apply,Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply,End.one_apply] at hh
  exact (U.smul_mem_iff (leadingCoeff_ne_zero.mpr hp)).mp hh

end Langlands.HarishChandra.Jacquet
