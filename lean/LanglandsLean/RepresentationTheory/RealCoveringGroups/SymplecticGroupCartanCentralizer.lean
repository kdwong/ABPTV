import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixCartan

/-! # The centralizer of the diagonal symplectic Lie Cartan -/

open Matrix LieAlgebra

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp ι ℝ

/-- Centralizing the diagonal symplectic Lie elements characterizes
the given diagonal symplectic subgroup.

Blueprint: unitary_shimura.type_c_compact_normalizer
-/
theorem mem_symplecticDiagonalMatrixSubgroup_iff_commutes_diagonal_lie
    (g : symplecticGroup ι ℝ) :
    g ∈ symplecticDiagonalMatrixSubgroup ι ↔
      ∀ X : M, X ∈ 𝔰𝔭 → X.IsDiag → Commute g.val X := by
  constructor
  · intro hg X _ hX
    have hg' : g.val.IsDiag := hg
    rw [← hg'.diagonal_diag, ← hX.diagonal_diag]
    exact Matrix.commute_diagonal _ _
  · intro h
    obtain ⟨v, hv⟩ := exists_injective_symplecticDiagonalCoordinate (ι := ι)
    let e := symplecticDiagonalCoordinate v
    have he := (h (diagonal e) (diagonal_symplectic_mem v) (isDiag_diagonal e)).eq
    change g.val.IsDiag
    intro p q hpq
    have hentry := congrArg (fun A : M ↦ A p q) he
    change (g.val * diagonal e) p q = (diagonal e * g.val) p q at hentry
    rw [mul_diagonal, diagonal_mul] at hentry
    have hzero : g.val p q * (e q - e p) = 0 := by
      rw [mul_sub, hentry, mul_comm (g.val p q) (e p), sub_self]
    exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr fun hp ↦ hpq (hv hp.symm))

end Langlands.RealCoveringGroups
