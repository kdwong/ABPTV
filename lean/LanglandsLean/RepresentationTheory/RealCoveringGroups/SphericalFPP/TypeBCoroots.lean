import LanglandsLean.AlgebraicGroups.RootData.RecognizeTypeBRootSet
import Mathlib.Tactic

/-! # The actual simple-coroot pairings in type B

The original root system is recognized from its coordinate root set.
The coroot formulas are then proved from its Cartan matrix and its actual
simple-root basis. No coroot normalization is assumed.
This belongs to task 12 of the fixed proof inventory.
-/

noncomputable section

open RootPairing Module
open scoped Classical

namespace Langlands.RealCoveringGroups

private theorem typeB_cartan_chain_column {r : ℕ} (k i : Fin r) :
    (CartanMatrix.B (r + 1) k.castSucc i.castSucc : ℝ) =
      ((if i.castSucc = k.castSucc then 1 else 0) - (if i.castSucc = k.succ then 1 else 0)) -
      ((if i.succ = k.castSucc then 1 else 0) - (if i.succ = k.succ then 1 else 0)) := by
  simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> norm_num at * <;> omega

private theorem typeB_cartan_chain_column_last {r : ℕ} (i : Fin r) :
    (CartanMatrix.B (r + 1) (Fin.last r) i.castSucc : ℝ) =
      (if i.castSucc = Fin.last r then 1 else 0) - (if i.succ = Fin.last r then 1 else 0) := by
  simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff, Fin.val_last, Fin.val_castSucc,
    Fin.val_succ]
  split_ifs <;> norm_num at * <;> omega

private theorem typeB_cartan_last_column {r : ℕ} (k : Fin r) :
    (CartanMatrix.B (r + 1) k.castSucc (Fin.last r) : ℝ) =
      2 * ((if Fin.last r = k.castSucc then 1 else 0) - (if Fin.last r = k.succ then 1 else 0)) := by
  simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff, Fin.val_last, Fin.val_castSucc,
    Fin.val_succ]
  split_ifs <;> norm_num at * <;> omega

/-- A root system with the standard B-coordinate roots admits an actual
base whose simple coroot pairings are the adjacent coordinate differences
and twice the last coordinate. This includes rank one.

Blueprint: unitary_shimura.orthogonal_spherical_bound
-/
theorem exists_typeB_simple_coroot_pairings
    {ι X Y : Type*} [Finite ι]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (P : RootPairing ι ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic]
    {r : ℕ} (e : Basis (Fin (r + 1)) ℝ X)
    (he : Set.range P.root = Langlands.RootData.rootSetB e) :
    ∃ (b : P.Base) (s : b.support ≃ Fin (r + 1)),
      (∀ i : Fin r, P.root (s.symm i.castSucc) = e i.castSucc - e i.succ) ∧
      P.root (s.symm (Fin.last r)) = e (Fin.last r) ∧
      (∀ (q : X) (i : Fin r), P.toLinearMap q (P.coroot (s.symm i.castSucc)) =
        e.equivFun q i.castSucc - e.equivFun q i.succ) ∧
      ∀ q : X, P.toLinearMap q (P.coroot (s.symm (Fin.last r))) =
        2 * e.equivFun q (Fin.last r) := by
  classical
  obtain ⟨b, s, hC, hroot⟩ :=
    Langlands.RootData.exists_based_hasCartanType_B_of_rootSetB P (by omega) e he
  have hrootAdj (i : Fin r) : P.root (s.symm i.castSucc) = e i.castSucc - e i.succ := by
    have h := hroot (s.symm i.castSucc)
    rw [s.apply_symm_apply] at h
    have hlt : (i.castSucc : ℕ) + 1 < r + 1 := by
      change (i : ℕ) + 1 < r + 1
      omega
    have hs : Order.succ i.castSucc = i.succ := by
      apply Fin.ext
      exact Fin.val_orderSucc_of_lt hlt
    simpa only [if_pos hlt, hs] using h
  have hrootLast : P.root (s.symm (Fin.last r)) = e (Fin.last r) := by
    have h := hroot (s.symm (Fin.last r))
    simpa only [s.apply_symm_apply, Fin.val_last, show ¬ r + 1 < r + 1 from lt_irrefl _,
      if_false] using h
  have hpair (k l : Fin (r + 1)) :
      P.toLinearMap (P.root (s.symm k)) (P.coroot (s.symm l)) =
        (CartanMatrix.B (r + 1) k l : ℝ) := by
    change P.pairing (s.symm k) (s.symm l) = _
    rw [← b.algebraMap_cartanMatrixIn_apply ℤ, show b.cartanMatrixIn ℤ = b.cartanMatrix from rfl,
      hC, s.apply_symm_apply, s.apply_symm_apply]
    rfl
  have hchain (i : Fin r) :
      P.coroot' (s.symm i.castSucc) = e.coord i.castSucc - e.coord i.succ := by
    apply (b.toWeightBasis.reindex s).ext
    intro k
    simp only [Basis.reindex_apply, b.toWeightBasis_apply]
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · change P.toLinearMap (P.root (s.symm (Fin.last r))) (P.coroot (s.symm i.castSucc)) = _
      rw [hpair, hrootLast]
      simpa [Basis.coord_apply, Finsupp.single_apply, eq_comm] using typeB_cartan_chain_column_last i
    · change P.toLinearMap (P.root (s.symm j.castSucc)) (P.coroot (s.symm i.castSucc)) = _
      rw [hpair, hrootAdj]
      convert typeB_cartan_chain_column j i using 1
      simp [Basis.coord_apply, Finsupp.single_apply, eq_comm]
  have hlast : P.coroot' (s.symm (Fin.last r)) = (2 : ℝ) • e.coord (Fin.last r) := by
    apply (b.toWeightBasis.reindex s).ext
    intro k
    simp only [Basis.reindex_apply, b.toWeightBasis_apply]
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · change P.toLinearMap (P.root (s.symm (Fin.last r))) (P.coroot (s.symm (Fin.last r))) = _
      rw [hpair, hrootLast]
      simp [CartanMatrix.B]
    · change P.toLinearMap (P.root (s.symm j.castSucc)) (P.coroot (s.symm (Fin.last r))) = _
      rw [hpair, hrootAdj]
      simpa [Basis.coord_apply, Finsupp.single_apply, eq_comm, mul_sub] using typeB_cartan_last_column j
  refine ⟨b, s, hrootAdj, hrootLast, ?_, ?_⟩
  · intro q i
    exact DFunLike.congr_fun (hchain i) q
  · intro q
    exact DFunLike.congr_fun hlast q

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.exists_typeB_simple_coroot_pairings
