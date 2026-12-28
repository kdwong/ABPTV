import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPower
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Continuity of the opposite root action in the nilradical filtration -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]
  (σ : g →ₗ⁅ℂ⁆ End ℂ V)

omit [Module.Finite ℂ g] in
private theorem weight_bracket {H X Y : g} {r c : ℝ}
    (hx : ⁅H,X⁆ = (r : ℂ) • X) (hy : ⁅H,Y⁆ = (c : ℂ) • Y) :
    ⁅H,⁅X,Y⁆⁆ = ((r+c : ℝ) : ℂ) • ⁅X,Y⁆ := by
  rw [leibniz_lie, hx, hy, smul_lie, lie_smul, Complex.ofReal_add, add_smul]

set_option maxHeartbeats 670000 in
/-- A weight vector acts continuously with a finite loss of filtration
degree, without any condition that the positive grading has depth one.

Blueprint: harish_chandra.jacquet_lowering
-/
theorem lowering {H : g} {R : Set g} {ε : ℝ} (hε : 0 < ε)
    (hR : ∀ Y ∈ R, ∃ c : ℝ, ε ≤ c ∧ ⁅H,Y⁆ = (c : ℂ) • Y)
    {X : g} {r : ℝ} (hx : ⁅H,X⁆ = (r : ℂ) • X) :
    ∃ d : ℕ, ∀ n, power (σ '' R) (n+d) ≤ (power (σ '' R) n).comap (σ X) := by
  obtain ⟨b, hb⟩ := ((ad ℂ g H).finite_hasEigenvalue.image Complex.re).bddAbove
  have bound (Z : g) (a : ℝ) (h : ⁅H,Z⁆ = (a : ℂ) • Z) (ha : b < a) : Z = 0 := by
    by_contra hn
    have he : (ad ℂ g H).HasEigenvalue (a : ℂ) :=
      End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr h, hn⟩
    exact ha.not_ge (hb ⟨(a : ℂ), he, Complex.ofReal_re a⟩)
  obtain ⟨d, hd⟩ := exists_nat_gt ((b-r)/ε)
  refine ⟨d, ?_⟩
  have hd' : b < r + d * ε := by linarith [(div_lt_iff₀ hε).mp hd]
  clear hd
  let N := σ '' R
  induction d generalizing X r with
  | zero =>
    have hz := bound X r hx (by simpa using hd')
    intro n v _
    change σ X v ∈ power N n
    rw [hz, map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  | succ d ih =>
    intro n
    induction n with
    | zero => exact fun _ _ ↦ Submodule.mem_top
    | succ n ih' =>
      rw [Nat.succ_add]
      refine power_le fun T hT v hv ↦ ?_
      obtain ⟨Y, hY, rfl⟩ := hT
      obtain ⟨c, hc, hy⟩ := hR Y hY
      have hbd : b < (r+c) + d * ε := by
        rw [Nat.cast_succ, add_mul, one_mul] at hd'
        linarith
      have h₁ : σ Y (σ X v) ∈ power N (n+1) := apply_mem (N := N)
        (Y := σ Y) (Set.mem_image_of_mem σ hY) (ih' hv)
      have h₂ : σ ⁅X,Y⁆ v ∈ power N (n+1) :=
        ih (weight_bracket hx hy) hbd (n+1) (by
          rw [Nat.succ_add, ← Nat.add_succ]
          exact hv)
      rw [σ.map_lie, Ring.lie_def, LinearMap.sub_apply, End.mul_apply, End.mul_apply] at h₂
      exact ((power N (n+1)).sub_mem_iff_left h₁).mp h₂

end Langlands.HarishChandra.Jacquet
