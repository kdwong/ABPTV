import Mathlib.Data.Real.Basic
import TauCeti.LinearAlgebra.RootSystem.Positive

/-! # Simple roots determined by the positive system

The support of a base of a finite crystallographic real root pairing is
determined by its positive roots. This identifies the simple coroots when
the same positive system is described in different Cartan coordinates.
-/

noncomputable section

namespace Langlands.RootData

open RootPairing

/-- Two bases with the same positive roots have the same simple-root
indices, and hence the same simple-coroot indices. -/
theorem rootBase_support_eq_of_isPos
    {ι X Y : Type*} [Finite ι] [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (P : RootPairing ι ℝ X Y)
    [P.IsCrystallographic] (b c : P.Base)
    (hpos : ∀ i, b.IsPos i ↔ c.IsPos i) : b.support = c.support := by
  ext i
  simp only [TauCeti.mem_support_iff_isPos_and_forall_ne_add, hpos]

/-- It suffices that every simple root of the first base is positive
for the second base. -/
theorem rootBase_support_eq_of_simple_isPos
    {ι X Y : Type*} [Finite ι] [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (P : RootPairing ι ℝ X Y)
    [P.IsCrystallographic] (b c : P.Base)
    (hpos : ∀ i ∈ b.support, c.IsPos i) : b.support = c.support := by
  have hforward (i : ι) (hi : b.IsPos i) : c.IsPos i := by
    refine hi.induction_on_add hpos ?_
    intro j k l he hj hk
    exact hj.add (hpos k hk) he
  apply rootBase_support_eq_of_isPos P b c
  intro i
  refine ⟨hforward i, ?_⟩
  intro hi
  by_contra hn
  letI := P.indexNeg
  have hneg : b.IsPos (-i) := (RootPairing.Base.IsPos.neg_iff_not b i).mpr hn
  exact ((RootPairing.Base.IsPos.neg_iff_not c i).mp (hforward (-i) hneg)) hi

end Langlands.RootData

#print axioms Langlands.RootData.rootBase_support_eq_of_isPos
#print axioms Langlands.RootData.rootBase_support_eq_of_simple_isPos
