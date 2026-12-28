import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetEstimate

/-! # An eigenvector criterion for the exponent estimate -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {A : End ℂ V} {N : Set (End ℂ V)} {U : Submodule ℂ V} {χ : ℂ}
  (hU : ∀ v ∈ U, A v ∈ U)
  (hN : ∀ v ∈ power N 1, A v ∈ power N 1)
  (ha : ∃ b : Polynomial ℂ, b ≠ 0 ∧ ∀ v ∈ U, aeval A b v ∈ power N 1)

include hU hN ha

/-- A common polynomial on the first quotient need not be square free.
To exclude a ray it suffices to exclude ordinary eigenvectors.

Blueprint: harish_chandra.jacquet_spectrum
-/
theorem excludesRay_iff :
    ExcludesRay A N χ U ↔ ∀ t : ℝ, 0 ≤ t → ∀ v ∈ U,
      A v - (χ - t) • v ∈ power N 1 → v ∈ power N 1 := by
  constructor
  · rintro ⟨b,hb,hk⟩ t ht v hv he
    have hm := ((power N 1).sub_mem_iff_right (hk v hv)).mp (polynomial_residue hN he b)
    simpa only [inv_smul_smul₀ (hb t ht)] using (power N 1).smul_mem (b.eval (χ-t))⁻¹ hm
  intro he
  let S := {b : Polynomial ℂ | b ≠ 0 ∧ ∀ v ∈ U, aeval A b v ∈ power N 1}
  obtain ⟨b,⟨h₀,hb⟩,hmin⟩ := (measure (fun b : Polynomial ℂ ↦ b.natDegree)).wf.has_min S ha
  refine ⟨b, fun t ht hz ↦ ?_, hb⟩
  obtain ⟨p,hp⟩ := dvd_iff_isRoot.mpr (show IsRoot b (χ - t) from hz)
  have hn : p ≠ 0 := fun e ↦ h₀ (by rw [hp,e,mul_zero])
  apply hmin p
  · refine ⟨hn, fun v hv ↦ he t ht _ (polynomial_mem hU p v hv) ?_⟩
    have h := hb v hv
    rwa [hp, map_mul, End.mul_apply, map_sub, aeval_X, aeval_C, LinearMap.sub_apply,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, End.one_apply] at h
  · change p.natDegree < b.natDegree
    rw [hp, natDegree_mul (X_sub_C_ne_zero _) hn, natDegree_X_sub_C]
    rw [add_comm]
    exact Nat.lt_succ_self _

/-- It is enough to have individual annihilators for a separating
family of dual vectors, with no uniformity in the degrees.

Blueprint: harish_chandra.jacquet_spectrum
-/
theorem excludesRay_of_tests (S : Set (Dual ℂ V))
    (hs : ∀ v ∈ U, (∀ f ∈ S, (∀ w ∈ power N 1, f w = 0) → f v = 0) → v ∈ power N 1)
    (hb : ∀ f ∈ S, ∃ b : Polynomial ℂ, (∀ t : ℝ, 0 ≤ t → b.eval (χ - t) ≠ 0) ∧
      ∀ v ∈ U, f (aeval A b v) = 0) :
    ExcludesRay A N χ U := by
  refine (excludesRay_iff hU hN ha).mpr fun t ht v hv he ↦ hs v hv fun f hf hz ↦ ?_
  obtain ⟨b,hn,hb⟩ := hb f hf
  have h := hz _ (polynomial_residue hN he b)
  rw [map_sub, hb _ hv, map_smul, smul_eq_mul, zero_sub, neg_eq_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (hn t ht)

end Langlands.HarishChandra.Jacquet
