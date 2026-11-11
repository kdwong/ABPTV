import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Analysis.Complex.Basic

/-!
# Simple modules determined by their original normalized cyclic coefficients

For an original vector v and original normalized linear functional l,
the coefficient is the actual function r ↦ l (r • v). Equality of these
functions identifies the original cyclic quotient kernels. The resulting
equivalence is over the original algebra and preserves the original
vectors and functionals.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

variable {R V W : Type*} [Ring R] [Algebra ℂ R]
  [AddCommGroup V] [Module R V] [Module ℂ V] [IsScalarTower ℂ R V]
  [AddCommGroup W] [Module R W] [Module ℂ W] [IsScalarTower ℂ R W]

private theorem eq_zero_of_all_functional_translates_eq_zero
    [IsSimpleModule R V] (l : V →ₗ[ℂ] ℂ) (v₀ : V) (hl : l v₀ ≠ 0)
    (v : V) (hv : ∀ r : R, l (r • v) = 0) : v = 0 := by
  let N : Submodule R V := {
    carrier := {x | ∀ r : R, l (r • x) = 0}
    zero_mem' := fun r ↦ by simp
    add_mem' := fun hx hy r ↦ by rw [smul_add, map_add, hx r, hy r, add_zero]
    smul_mem' := fun r x hx s ↦ by
      rw [← mul_smul]
      exact hx (s * r) }
  have hN : N = ⊥ := (eq_bot_or_eq_top N).resolve_right (by
    intro ht
    have hmem : v₀ ∈ N := by rw [ht]; exact Submodule.mem_top
    have hz := hmem (1 : R)
    rw [one_smul] at hz
    exact hl hz)
  have hmem : v ∈ N := hv
  rw [hN, Submodule.mem_bot] at hmem
  exact hmem

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Equality of the original normalized cyclic coefficients of two
simple modules gives the unique original algebra-linear equivalence
carrying the prescribed vectors and preserving the original functionals.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem existsUnique_linearEquiv_of_equal_normalized_cyclic_coefficients
    [IsSimpleModule R V] [IsSimpleModule R W]
    (v : V) (w : W) (lV : V →ₗ[ℂ] ℂ) (lW : W →ₗ[ℂ] ℂ)
    (hlV : lV v = 1) (hlW : lW w = 1)
    (hcoeff : ∀ r : R, lV (r • v) = lW (r • w)) :
    ∃! e : V ≃ₗ[R] W,
      (∀ r : R, e (r • v) = r • w) ∧ ∀ x : V, lW (e x) = lV x := by
  have hv : v ≠ 0 := by
    intro hz
    have h := hlV
    rw [hz, map_zero] at h
    exact zero_ne_one h
  have hw : w ≠ 0 := by
    intro hz
    have h := hlW
    rw [hz, map_zero] at h
    exact zero_ne_one h
  let pV := LinearMap.toSpanSingleton R V v
  let pW := LinearMap.toSpanSingleton R W w
  have hpV : Function.Surjective pV := IsSimpleModule.toSpanSingleton_surjective R hv
  have hpW : Function.Surjective pW := IsSimpleModule.toSpanSingleton_surjective R hw
  have hker : pV.ker = pW.ker := by
    ext r
    constructor
    · intro hr
      apply eq_zero_of_all_functional_translates_eq_zero (R := R) lW w
        (by rw [hlW]; exact one_ne_zero)
      intro s
      change lW (s • (r • w)) = 0
      rw [← mul_smul, ← hcoeff, mul_smul]
      change lV (s • pV r) = 0
      rw [LinearMap.mem_ker.mp hr, smul_zero, map_zero]
    · intro hr
      apply eq_zero_of_all_functional_translates_eq_zero (R := R) lV v
        (by rw [hlV]; exact one_ne_zero)
      intro s
      change lV (s • (r • v)) = 0
      rw [← mul_smul, hcoeff, mul_smul]
      change lW (s • pW r) = 0
      rw [LinearMap.mem_ker.mp hr, smul_zero, map_zero]
  let eV := pV.quotKerEquivOfSurjective hpV
  let eW := pW.quotKerEquivOfSurjective hpW
  let q := Submodule.quotEquivOfEq pV.ker pW.ker hker
  let e : V ≃ₗ[R] W := eV.symm.trans (q.trans eW)
  have he (r : R) : e (r • v) = r • w := by
    change eW (q (eV.symm (pV r))) = pW r
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply,
      Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  have hl (x : V) : lW (e x) = lV x := by
    obtain ⟨r, rfl⟩ := hpV x
    change lW (e (r • v)) = lV (r • v)
    rw [he]
    exact (hcoeff r).symm
  refine ⟨e, ⟨he, hl⟩, ?_⟩
  intro e' he'
  apply LinearEquiv.ext
  intro x
  obtain ⟨r, rfl⟩ := hpV x
  exact (he'.1 r).trans (he r).symm

end Langlands.RealCoveringGroups
