import LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantHermitianForms
import Mathlib.RepresentationTheory.Continuous.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic

/-!
# Finite-index invariant forms with the original norm bounds

The original subgroup-invariant Hermitian form is averaged over the
finite coset space. The identity coset retains its positive lower bound;
the actual finitely many operator norms give its upper bound. Thus the
averaging step retains the prescribed norm topology. No semisimplicity
or Type I summand assertion is assumed or concluded here.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped BigOperators

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
/-- An invariant Hermitian form on the whole finite-index restriction,
bounded above and below in the prescribed norm, gives a whole-group
invariant Hermitian form with bounds in that same original norm.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_finiteIndex_invariant_hermitianForm_with_norm_bounds
    {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (π : ContRepresentation ℂ G V) (H : Subgroup G) [H.FiniteIndex]
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : b.IsSymm)
    (hH : ∀ (h : H) (v w : V), b (π h v) (π h w) = b v w)
    (a B : ℝ) (ha : 0 < a) (hB : 0 < B)
    (hlower : ∀ v : V, a * ‖v‖ ^ 2 ≤ (b v v).re)
    (hupper : ∀ v : V, (b v v).re ≤ B * ‖v‖ ^ 2) :
    ∃ (bG : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (BG : ℝ),
      bG.IsSymm ∧
      (∀ (g : G) (v w : V), bG (π g v) (π g w) = bG v w) ∧
      0 < BG ∧
      (∀ v : V, a * ‖v‖ ^ 2 ≤ (bG v v).re) ∧
      ∀ v : V, (bG v v).re ≤ BG * ‖v‖ ^ 2 := by
  classical
  let := Fintype.ofFinite (G ⧸ H)
  let ρ := π.toRepresentation
  let form (g : G) : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
      (fun v w ↦ b (ρ g⁻¹ v) (ρ g⁻¹ w))
      (fun v w x ↦ by simp)
      (fun z v w ↦ by simp)
      (fun v w x ↦ by simp)
      (fun z v w ↦ by simp)
  have hform (g : G) (v w : V) :
      form g v w = b (π g⁻¹ v) (π g⁻¹ w) := rfl
  have hcoset (x y : G) (hxy : QuotientGroup.leftRel H x y) : form x = form y := by
    let h : H := ⟨x⁻¹ * y, QuotientGroup.leftRel_apply.mp hxy⟩
    have hy : y = x * (h : G) := by simp [h]
    have hpoint (v : V) : ρ y⁻¹ v = ρ (h⁻¹ : H) (ρ x⁻¹ v) := by
      rw [hy, mul_inv_rev, map_mul, Module.End.mul_apply]
    ext v w
    change b (ρ x⁻¹ v) (ρ x⁻¹ w) = b (ρ y⁻¹ v) (ρ y⁻¹ w)
    rw [hpoint, hpoint]
    exact (hH h⁻¹ _ _).symm
  let c : G ⧸ H → V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ := Quotient.lift form hcoset
  let bG : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ := ∑ q : G ⧸ H, c q
  have hsum (v w : V) : bG v w = ∑ q : G ⧸ H, c q v w := by
    simp only [bG, LinearMap.sum_apply]
  have hout (q : G ⧸ H) (v w : V) :
      c q v w = b (π q.out⁻¹ v) (π q.out⁻¹ w) := by
    have hq : (QuotientGroup.mk q.out : G ⧸ H) = q := Quotient.out_eq q
    rw [← hq]
    rfl
  have hnonnegative (q : G ⧸ H) (v : V) : 0 ≤ (c q v v).re := by
    rw [hout]
    exact (mul_nonneg ha.le (sq_nonneg _)).trans (hlower _)
  have hidentity (v : V) : c (QuotientGroup.mk (1 : G)) v v = b v v := by
    change b (ρ (1 : G)⁻¹ v) (ρ (1 : G)⁻¹ v) = b v v
    simp only [inv_one, map_one, Module.End.one_apply]
  have hGsymm : bG.IsSymm := by
    constructor
    intro v w
    rw [hsum, hsum, map_sum]
    apply Finset.sum_congr rfl
    intro q _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    change star (form g v w) = form g w v
    rw [hform, hform]
    exact hb.eq _ _
  have hGinvariant (g : G) (v w : V) : bG (π g v) (π g w) = bG v w := by
    rw [hsum, hsum]
    let e : (G ⧸ H) ≃ (G ⧸ H) := MulAction.toPerm (g⁻¹ : G)
    refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans (Equiv.sum_comp e _)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    change form x (ρ g v) (ρ g w) = form (g⁻¹ * x) v w
    simp only [form, mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]
  have hGlower (v : V) : a * ‖v‖ ^ 2 ≤ (bG v v).re := by
    apply (hlower v).trans
    rw [hsum, Complex.re_sum]
    have h := Finset.single_le_sum
      (fun (q : G ⧸ H) (_ : q ∈ Finset.univ) ↦ hnonnegative q v)
      (Finset.mem_univ (QuotientGroup.mk (1 : G) : G ⧸ H))
    simpa only [hidentity] using h
  let C : ℝ := B * ∑ q : G ⧸ H, ‖π q.out⁻¹‖ ^ 2
  have hC : 0 ≤ C := mul_nonneg hB.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hGupper (v : V) : (bG v v).re ≤ (C + 1) * ‖v‖ ^ 2 := by
    have hterm (q : G ⧸ H) :
        (c q v v).re ≤ B * ‖π q.out⁻¹‖ ^ 2 * ‖v‖ ^ 2 := by
      rw [hout]
      have hnorm := (π q.out⁻¹).le_opNorm v
      have hsquare : ‖π q.out⁻¹ v‖ ^ 2 ≤ ‖π q.out⁻¹‖ ^ 2 * ‖v‖ ^ 2 := by
        calc
          _ ≤ (‖π q.out⁻¹‖ * ‖v‖) ^ 2 := by
            nlinarith [norm_nonneg (π q.out⁻¹ v), norm_nonneg (π q.out⁻¹), norm_nonneg v]
          _ = _ := by ring
      exact (hupper _).trans (by
        have h := mul_le_mul_of_nonneg_left hsquare hB.le
        nlinarith)
    calc
      (bG v v).re = ∑ q : G ⧸ H, (c q v v).re := by rw [hsum, Complex.re_sum]
      _ ≤ ∑ q : G ⧸ H, B * ‖π q.out⁻¹‖ ^ 2 * ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun q _ ↦ hterm q
      _ = C * ‖v‖ ^ 2 := by simp only [C, Finset.mul_sum, Finset.sum_mul]
      _ ≤ (C + 1) * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
  exact ⟨bG, C + 1, hGsymm, hGinvariant, by linarith, hGlower, hGupper⟩

end Langlands.RealCoveringGroups
