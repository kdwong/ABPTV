import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.CartanWeightSpan
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Comparing two centralizers by their vanishing roots -/

noncomputable section

open LieAlgebra LieModule Module

namespace Langlands.HarishChandra.Jacquet

variable {s : Type*} [LieRing s] [LieAlgebra ℂ s] [FiniteDimensional ℂ s] [IsKilling ℂ s]
  {t : LieSubalgebra ℂ s} [t.IsCartanSubalgebra]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1500000 in
/-- Inclusion of Lie centralizers for Cartan elements with nested sets of vanishing roots.

Blueprint: harish_chandra.root_centralizers
-/
theorem root_centralizer_mono (X Y : t) (h : ∀ α : t.root, α.val X = 0 → α.val Y = 0)
    (W : s) (hX : ⁅(X : s),W⁆ = 0) : ⁅(Y : s),W⁆ = 0 := by
  let D := ad ℂ s (X : s)
  let V := ⨆ z : ℂ, ⨆ (_ : z ≠ 0), D.eigenspace z
  have him : (⊤ : LieSubmodule ℂ t s).toSubmodule ≤ V.comap (ad ℂ s (Y : s)) := by
    have he := congrArg LieSubmodule.toSubmodule
      (LieModule.eq_iSup_inf_genWeightSpace ℂ t s ⊤)
    rw [LieSubmodule.iSup_toSubmodule] at he
    rw [he]
    refine iSup_le fun α Z hZ ↦ ?_
    have hα : Z ∈ rootSpace t (α : t → ℂ) := hZ.2
    change ⁅Y,Z⁆ ∈ V
    rw [IsKilling.lie_eq_smul_of_mem_rootSpace hα Y]
    by_cases hy : α Y = 0
    · rw [hy,zero_smul]
      exact Submodule.zero_mem _
    have hn : α.IsNonZero := fun hz ↦ hy (congrFun hz.eq Y)
    have hx : α X ≠ 0 := fun hz ↦ hy (h ⟨α,by simpa [LieSubalgebra.root] using hn⟩ hz)
    exact V.smul_mem _ (Submodule.mem_iSup_of_mem (α X) (Submodule.mem_iSup_of_mem hx
      (End.mem_eigenspace_iff.mpr (IsKilling.lie_eq_smul_of_mem_rootSpace hα X))))
  have hXY : ⁅(X : s),(Y : s)⁆ = 0 := congrArg Subtype.val (trivial_lie_zero t t X Y)
  have hy : ⁅(Y : s),W⁆ ∈ D.eigenspace 0 := by
    rw [End.mem_eigenspace_iff,zero_smul]
    change ⁅(X : s),⁅(Y : s),W⁆⁆ = 0
    rw [leibniz_lie,hXY,hX,zero_lie,lie_zero,zero_add]
  exact Submodule.disjoint_def.mp (D.eigenspaces_iSupIndep 0) _ hy
    (him (show W ∈ (⊤ : LieSubmodule ℂ t s).toSubmodule from trivial))

end Langlands.HarishChandra.Jacquet
