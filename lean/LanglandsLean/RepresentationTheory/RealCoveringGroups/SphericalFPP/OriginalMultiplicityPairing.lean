import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Basis.Basic

/-! # The original multiplicity pairing as a finite trace

Let a multiplicity space be realized injectively as linear maps from a
finite-dimensional compact representation into the common compact picture.
The finite trace of its positive compact pairing is a positive definite
Hermitian pairing on that original multiplicity space. No choice of a
separate positive multiplicity form is required.
-/

noncomputable section

open Module

namespace Langlands.RealCoveringGroups

set_option maxHeartbeats 400000 in
/-- The finite trace of the original compact pairing supplies the
positive definite Hermitian pairing on its multiplicity space. -/
theorem exists_multiplicity_pairing_of_original_compact_pairing
    {ι U V M : Type*} [Fintype ι]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup M] [Module ℂ M]
    (b : InnerProductSpace.Core ℂ V) (e : Basis ι ℂ U)
    (Φ : M →ₗ[ℂ] (U →ₗ[ℂ] V)) (hΦ : Function.Injective Φ) :
    ∃ c : InnerProductSpace.Core ℂ M,
      ∀ x y, c.inner x y = ∑ i, b.inner (Φ x (e i)) (Φ y (e i)) := by
  classical
  let B (x y : M) : ℂ := ∑ i, b.inner (Φ x (e i)) (Φ y (e i))
  have hnon (x : M) (i : ι) : 0 ≤ (b.inner (Φ x (e i)) (Φ x (e i))).re :=
    b.re_inner_nonneg _
  let c : InnerProductSpace.Core ℂ M :=
    { inner := B
      conj_inner_symm := fun x y ↦ by
        change star (∑ i, b.inner (Φ y (e i)) (Φ x (e i))) =
          ∑ i, b.inner (Φ x (e i)) (Φ y (e i))
        rw [star_sum]
        exact Finset.sum_congr rfl (fun i _ ↦ b.conj_inner_symm _ _)
      re_inner_nonneg := fun x ↦ by
        change (∑ i, b.inner (Φ x (e i)) (Φ x (e i))).re ≥ 0
        rw [Complex.re_sum]
        exact Finset.sum_nonneg (fun i _ ↦ hnon x i)
      add_left := fun x y z ↦ by
        change B (x + y) z = B x z + B y z
        simp only [B, map_add, LinearMap.add_apply, b.add_left, Finset.sum_add_distrib]
      smul_left := fun x y z ↦ by
        change B (z • x) y = star z * B x y
        simp only [B, map_smul, LinearMap.smul_apply, b.smul_left, Finset.mul_sum,
          starRingEnd_apply]
      definite := fun x hx ↦ by
        have hsum : ∑ i, (b.inner (Φ x (e i)) (Φ x (e i))).re = 0 := by
          rw [← Complex.re_sum]
          change (B x x).re = 0
          rw [hx]
          rfl
        have hzero (i : ι) : Φ x (e i) = 0 := by
          have hre : (b.inner (Φ x (e i)) (Φ x (e i))).re = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hnon x j)).mp hsum i (Finset.mem_univ i)
          have him : (b.inner (Φ x (e i)) (Φ x (e i))).im = 0 := by
            have h := congrArg Complex.im (b.conj_inner_symm (Φ x (e i)) (Φ x (e i)))
            simp only [Complex.conj_im] at h
            linarith
          exact b.definite _ (Complex.ext hre him)
        have hmap : Φ x = 0 := e.ext (fun i ↦ hzero i)
        exact hΦ (hmap.trans Φ.map_zero.symm) }
  exact ⟨c, fun _ _ ↦ rfl⟩

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.exists_multiplicity_pairing_of_original_compact_pairing
