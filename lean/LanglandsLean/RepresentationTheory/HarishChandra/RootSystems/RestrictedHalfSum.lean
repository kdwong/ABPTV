import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylExponent

/-! # Half sums with restricted root multiplicities -/

noncomputable section

open scoped Classical
open RootPairing TauCeti

namespace Langlands.RealCoveringGroups

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) (b : P.Base) (m : ι → ℝ)

/-- The half sum includes multiplicities. A doubled root contributes
twice its multiplicity to the coefficient of the indivisible root.

Blueprint: unitary_shimura.restricted_half_sum
-/
def restrictedHalfSum : X :=
  (2 : ℝ)⁻¹ • ∑ i, if b.IsPos i then m i • P.root i else 0

/-- Shift from the inverse powers for positive roots with negative
inverse image.

Blueprint: unitary_shimura.restricted_half_sum
-/
def inversionShift (w : P.weylGroup) : X :=
  ∑ i, if i ∈ inversions P b w⁻¹ then m i • P.root i else 0

/-- The mandatory inverse powers cancel the change of half sum.

Blueprint: unitary_shimura.restricted_half_sum
-/
theorem restrictedHalfSum_sub
    (hm : ∀ (v : P.weylGroup) i, m (P.weylGroupToPerm v i) = m i) (w : P.weylGroup) :
    restrictedHalfSum P b m - w • restrictedHalfSum P b m = inversionShift P b m w := by
  let := P.indexNeg
  let f := fun i ↦ if b.IsPos i then m i • P.root i else 0
  let g := fun i ↦ if b.IsPos (P.weylGroupToPerm w⁻¹ i) then m i • P.root i else 0
  let h := fun i ↦ if i ∈ inversions P b w⁻¹ then m i • P.root i else 0
  have he : w • ∑ i, f i = ∑ i, g i := by
    rw [← Equiv.sum_comp (P.weylGroupToPerm w) g,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [f,g,map_inv,Equiv.Perm.inv_def,Equiv.symm_apply_apply,hm]
    split
    · rw [smul_comm w (m i),P.weylGroup_apply_root]
    · exact smul_zero _
  have hh (i) : f i - g i = h i + h (-i) := by
    have hn : m (-i) = m i := hm (RootPairing.weylGroup.ofIdx P i) i
    have hr : P.root (-i) = -P.root i := (P.root_reflectionPerm i i).trans (P.reflection_apply_self i)
    simp only [f,g,h,mem_inversions,Base.IsPos.neg_iff_not,P.weylGroupToPerm_neg,hn,hr,smul_neg]
    by_cases hi : b.IsPos i <;> by_cases hj : b.IsPos (P.weylGroupToPerm w⁻¹ i) <;>
      simp only [hi,hj] <;> simp
  change (2 : ℝ)⁻¹ • (∑ i, f i) - w • ((2 : ℝ)⁻¹ • (∑ i, f i)) = ∑ i, h i
  rw [smul_comm w (2 : ℝ)⁻¹,he,← smul_sub,← Finset.sum_sub_distrib]
  simp_rw [hh]
  have hn : ∑ i, h (-i) = ∑ i, h i := Equiv.sum_comp (Equiv.neg ι) h
  rw [Finset.sum_add_distrib,hn,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

end Langlands.RealCoveringGroups
