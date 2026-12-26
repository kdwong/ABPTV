import LanglandsLean.RepresentationTheory.RealCoveringGroups.PairedNegativeClifford

/-! # The even Clifford action is the commutant of exterior parity -/

noncomputable section

open CliffordAlgebra Module LinearMap

namespace Langlands.RealCoveringGroups

variable {M V : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup V] [Module ℂ V]

/-- In a complex Clifford algebra, the fixed points of the grade
involution form precisely the even Clifford subalgebra. -/
theorem cliffordInvolute_eq_self_iff_mem_even (Q : QuadraticForm ℂ M)
    (x : CliffordAlgebra Q) : CliffordAlgebra.involute x = x ↔ x ∈ CliffordAlgebra.even Q := by
  constructor
  · intro h
    have hx : x ∈ CliffordAlgebra.evenOdd Q 0 ⊔ CliffordAlgebra.evenOdd Q 1 := by
      rw [(CliffordAlgebra.evenOdd_isCompl Q).sup_eq_top]
      trivial
    obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp hx
    have ha : u + -v = u + v := calc
      _ = CliffordAlgebra.involute u + CliffordAlgebra.involute v := by
        rw [CliffordAlgebra.involute_eq_of_mem_even hu, CliffordAlgebra.involute_eq_of_mem_odd hv]
      _ = CliffordAlgebra.involute (u + v) := (map_add _ _ _).symm
      _ = _ := by rw [he, h]
    have hv' : -v = v := add_left_cancel ha
    have ht : (2 : ℂ) • v = 0 := by
      rw [two_smul]
      exact (congrArg (fun z ↦ v + z) hv'.symm).trans (by simp)
    have hv₀ : v = 0 := (smul_eq_zero.mp ht).resolve_left (by norm_num)
    rw [hv₀, add_zero] at he
    exact he ▸ hu
  · exact CliffordAlgebra.involute_eq_of_mem_even

end Langlands.RealCoveringGroups
