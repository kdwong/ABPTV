import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootPairingMetaplecticParity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootCommutatorNormalizedForm

/-! # Associated lattice image from the actual root-system branch

The retained branch is simply laced or G₂; its odd reciprocal lengths are derived
rather than assumed. The dual branch uses the normalized form directly.
-/

noncomputable section
namespace Langlands.RealCoveringGroups
variable {I X Y : Type*} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    (P : RootPairing I ℚ X Y) [Fintype I] [P.IsRootSystem] [P.IsCrystallographic]
    [P.IsReduced] [P.IsIrreducible]
    (long : I)
    (hmax : ∀ j, P.RootForm (P.root j) (P.root j) ≤ P.RootForm (P.root long) (P.root long))
    (t : I → ℤ) (ht : ∀ i, (t i : ℚ) * relativeRootLength P long i = 1)

omit [P.IsRootSystem] in
include hmax ht in
/-- The actual retained-branch hypothesis implies the required odd reciprocals. -/
theorem odd_reciprocals_of_retained
    (hret : (∀ i, relativeRootLength P long i = 1) ∨ P.IsG2) :
    ∀ i, ¬ (2 : ℤ) ∣ t i := by
  intro i
  apply (isG2_or_maximal_iff_odd_reciprocal P long i hmax (t i) (ht i)).mp
  rcases hret with h | h
  · exact Or.inr ((relativeRootLength_eq_one_iff_maximal P long i hmax).mp (h i))
  · exact Or.inl h

include hmax in
/-- The retained lattice image is the even-pairing radical, with no extra
oddness assumption beyond the actual paper branch. -/
theorem mem_range_associatedLatticeMap_of_retained_iff
    (hret : (∀ i, relativeRootLength P long i = 1) ∨ P.IsG2)
    (x : P.corootSpan ℤ) :
    x ∈ (associatedLatticeMap P (associatedScaling : Y ≃ₗ[ℚ] Y).toLinearMap
      (P.corootSpan ℤ)).range ↔
      ∀ y, (2 : ℤ) ∣ integralNormalizedCorootForm P long t ht x y := by
  exact mem_range_associatedLatticeMap_iff P long t
    (odd_reciprocals_of_retained P long hmax t ht hret) ht _
    (cast_integralNormalizedCorootForm P long t ht) x

end Langlands.RealCoveringGroups


