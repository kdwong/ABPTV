import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Vanishing of traces involving the commutator with a solvable ideal -/

noncomputable section

open Module LieAlgebra LieModule

namespace Langlands.HarishChandra

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] (I : LieIdeal ℂ L)
  [LieAlgebra.IsSolvable I] (x y : L) (z : I)

set_option backward.isDefEq.respectTransparency false in
private theorem killed_weight (V : Type*) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [LieRingModule L V] [LieModule ℂ L V] [Nontrivial V] :
    ∃ W : LieSubmodule ℂ L V, Nontrivial W ∧ ∀ v ∈ W, ⁅⁅x,z.val⁆,⁅y,v⁆⁆ = 0 := by
  obtain ⟨χ,hχ⟩ := exists_nontrivial_weightSpace_of_isSolvable ℂ I V
  let W : LieSubmodule ℂ L V := weightSpaceOfIsLieTower ℂ V χ
  have hw (u : V) (hu : u ∈ W) : ⁅z.val,u⁆ = χ z • u :=
    (mem_weightSpace (χ : I → ℂ) u).mp hu z
  refine ⟨W,hχ,fun v hv ↦ ?_⟩
  have hv' : ⁅y,v⁆ ∈ W := W.lie_mem hv
  rw [lie_lie,hw _ hv',hw _ (W.lie_mem hv'),lie_smul,sub_self]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1550000 in
private theorem solvable_nilpotent (n : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] [LieRingModule L V] [LieModule ℂ L V] (h : finrank ℂ V ≤ n) :
    _root_.IsNilpotent (toEnd ℂ L V ⁅x,z.val⁆ * toEnd ℂ L V y) := by
  induction n generalizing V with
  | zero =>
    have : Subsingleton V := finrank_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    exact ⟨1,Subsingleton.elim _ _⟩
  | succ n ih =>
    cases subsingleton_or_nontrivial V with
    | inl hsub => exact ⟨1,Subsingleton.elim _ _⟩
    | inr hne =>
      obtain ⟨W,hW,hw⟩ := killed_weight I x y z V
      have hd : finrank ℂ (V ⧸ W) ≤ n := by
        change finrank ℂ (V ⧸ W.toSubmodule) ≤ n
        have hp : 0 < finrank ℂ W.toSubmodule := finrank_pos
        have he := W.toSubmodule.finrank_quotient_add_finrank
        omega
      obtain ⟨k,hk⟩ := ih (V ⧸ W) hd
      let q := LieSubmodule.Quotient.mk' W
      let T := toEnd ℂ L V ⁅x,z.val⁆ * toEnd ℂ L V y
      let S := toEnd ℂ L (V ⧸ W) ⁅x,z.val⁆ * toEnd ℂ L (V ⧸ W) y
      have he (r : ℕ) (v : V) : q ((T^r) v) = (S^r) (q v) := by
        induction r with
        | zero => rw [pow_zero,pow_zero,End.one_apply,End.one_apply]
        | succ r hr =>
          rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply]
          change q ⁅⁅x,z.val⁆,⁅y,(T^r) v⁆⁆ = ⁅⁅x,z.val⁆,⁅y,(S^r) (q v)⁆⁆
          rw [LieModuleHom.map_lie,LieModuleHom.map_lie,hr]
      refine ⟨k+1,LinearMap.ext fun v ↦ ?_⟩
      have hk' : S^k = 0 := hk
      have hmem : (T^k) v ∈ W := (LieSubmodule.Quotient.mk_eq_zero W).mp
        ((he k v).trans (by rw [hk'];rfl))
      rw [pow_succ',End.mul_apply]
      exact hw _ hmem

/-- The trace form annihilates the commutator with a solvable ideal.

Blueprint: harish_chandra.solvable_trace
-/
theorem solvable_trace (V : Type*) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [LieRingModule L V] [LieModule ℂ L V] :
    LinearMap.trace ℂ V (toEnd ℂ L V ⁅x,z.val⁆ * toEnd ℂ L V y) = 0 :=
  (LinearMap.isNilpotent_trace_of_isNilpotent
    (solvable_nilpotent I x y z (finrank ℂ V) V le_rfl)).eq_zero

end Langlands.HarishChandra
