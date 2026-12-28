import Mathlib.Tactic.Abel
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.TorsionDecomposition

/-! # A shifted map on the associated quotient of a filtration -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {E T W : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup T] [Module ℂ T]
  [AddCommGroup W] [Module ℂ W] {B : End ℂ W} {U : Submodule ℂ W} {δ : ℂ}

/-- An intertwining identity up to a shift modulo a stable subspace
suffices for generalized weight vectors of every order.

Blueprint: harish_chandra.filtered_weight
-/
theorem filtered_weight {C : End ℂ T} {S : Submodule ℂ T}
    (hU : ∀ v ∈ U, B v ∈ U) (hS : ∀ v ∈ S, C v ∈ S)
    (j : T →ₗ[ℂ] W) (hj : ∀ v ∈ S, B (j v) - j (C v) - δ • j v ∈ U)
    (μ : ℂ) {v : T} (hv : v ∈ S) (k : ℕ) :
    ((B - (μ + δ) • 1) ^ k) (j v) - j (((C - μ • 1) ^ k) v) ∈ U := by
  induction k generalizing v with
  | zero => rw [pow_zero,pow_zero,End.one_apply,End.one_apply,sub_self]; exact U.zero_mem
  | succ k ih =>
    have hs : (C - μ • 1) v ∈ S := S.sub_mem (hS _ hv) (S.smul_mem _ hv)
    have h : (B - (μ + δ) • 1) (j v) - j ((C - μ • 1) v) ∈ U := by
      rw [LinearMap.sub_apply,LinearMap.smul_apply,End.one_apply,LinearMap.sub_apply,
        LinearMap.smul_apply,End.one_apply,map_sub,map_smul,add_smul]
      convert hj _ hv using 1
      abel
    have hm (n : ℕ) : ((B - (μ + δ) • 1) ^ n) ((B - (μ + δ) • 1) (j v) -
        j ((C - μ • 1) v)) ∈ U := by
      induction n with
      | zero => rw [pow_zero,End.one_apply]; exact h
      | succ n hn =>
        rw [pow_succ',End.mul_apply]
        exact U.sub_mem (hU _ hn) (U.smul_mem _ hn)
    have ht := hm k
    rw [map_sub] at ht
    rw [pow_succ,pow_succ,End.mul_apply,End.mul_apply]
    have he := U.add_mem ht (ih hs)
    rwa [sub_add_sub_cancel] at he

/-- A shift bound for the full-dual torsion gives the corresponding
bound in a quotient without a diagonalizability hypothesis.

Blueprint: harish_chandra.filtered_weight
-/
theorem torsion_image {N : Set (End ℂ E)} [Module.Finite ℂ (Submodule.span ℂ N)]
    [Module.Finite ℂ (E ⧸ power N 1)] {H : End ℂ E}
    (hH : ∀ Y ∈ N, H * Y - Y * H ∈ Submodule.span ℂ N)
    (hU : ∀ v ∈ U, B v ∈ U) (j : Dual ℂ E →ₗ[ℂ] W)
    (hj : ∀ v ∈ torsion N, B (j v) - j ((-H.dualMap) v) - δ • j v ∈ U)
    {r : ℝ} (hb : ∀ f : Dual ℂ E, f ≠ 0 → f ∈ torsion N → ∀ (μ : ℂ) (k : ℕ),
      ((-H.dualMap - μ • 1) ^ k) f = 0 → (μ + δ).re < r) :
    (torsion N).map j ≤ Submodule.span ℂ {v | ∃ μ : ℂ, μ.re < r ∧
      ∃ k : ℕ, ((B - μ • 1) ^ k) v ∈ U} := by
  have hs (v) (hv : v ∈ torsion N) : (-H.dualMap) v ∈ torsion N := by
    obtain ⟨k,hk⟩ := mem_torsion.mp hv
    refine ⟨k,fun y hy ↦ ?_⟩
    change -v (H y) = 0
    rw [hk _ (stable H hH k hy),neg_zero]
  apply Submodule.map_le_iff_le_comap.mpr
  refine (torsion_decomposition H hH).trans (Submodule.span_le.mpr ?_)
  rintro f ⟨hf,ht,μ,k,hk⟩
  have he := filtered_weight hU hs j hj μ ht k
  rw [hk,map_zero,sub_zero] at he
  exact Submodule.subset_span ⟨μ+δ,hb _ hf ht μ k hk,k,he⟩

end Langlands.HarishChandra.Jacquet
