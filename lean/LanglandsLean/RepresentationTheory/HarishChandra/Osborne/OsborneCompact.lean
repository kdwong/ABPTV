import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.ScalarConjugation
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.HarishChandraModules

/-! # Compact invariance of the trace operators -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {P : HarishChandraPair K g}
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι g)

set_option maxHeartbeats 850000 in
/-- The trace of a power of a covariant matrix is a compact endomorphism
even though the entries need not commute.

Blueprint: harish_chandra.osborne_compact
-/
theorem compact_trace (h : IsGKModule P ρ σ)
    (ha : ∀ k, ∃ U V : Matrix ι ι ℂ, U * V = 1 ∧ V * U = 1 ∧
      ∀ j l, P.adjoint k (A j l) = ∑ p, ∑ q, (U j p * V q l) • A p q)
    (n : ℕ) (k : K) : (A.map σ ^ n).trace * ρ k = ρ k * (A.map σ ^ n).trace := by
  obtain ⟨U,B,hu,hb,he⟩ := ha k
  have hk : ρ k * ρ k⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  have hk' : ρ k⁻¹ * ρ k = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  let φ : End ℂ V →+* End ℂ V :=
    { toFun := fun X ↦ ρ k * X * ρ k⁻¹
      map_zero' := by rw [mul_zero,zero_mul]
      map_one' := by rw [mul_one,hk]
      map_add' := fun X Y ↦ by rw [mul_add,add_mul]
      map_mul' := fun X Y ↦ by
        rw [← mul_assoc,← mul_assoc,← mul_assoc,
          mul_assoc _ (ρ k⁻¹) (ρ k),hk',mul_one] }
  have hφ (X) : φ (σ X) = σ (P.adjoint k X) := by
    have hx : ρ k * σ X = σ (P.adjoint k X) * ρ k :=
      LinearMap.ext (h.2.1 k X)
    change ρ k * σ X * ρ k⁻¹ = _
    rw [hx,mul_assoc,hk,mul_one]
  have hh : (A.map σ).map φ = U.map (algebraMap ℂ (End ℂ V)) * A.map σ *
      B.map (algebraMap ℂ (End ℂ V)) := by
    rw [mul_assoc]
    ext j l : 1
    simp only [Matrix.map_apply,hφ,he,map_sum,map_smul,Matrix.mul_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Algebra.smul_def,map_mul,mul_assoc,Algebra.commutes (B q l)]
  have ht := trace_scalar_conjugation U B hu hb (A.map σ) φ hh n
  change ρ k * (A.map σ ^ n).trace * ρ k⁻¹ = _ at ht
  nth_rw 1 [← ht]
  rw [mul_assoc _ (ρ k⁻¹) (ρ k),hk',mul_one]

end Langlands.HarishChandra.Osborne
