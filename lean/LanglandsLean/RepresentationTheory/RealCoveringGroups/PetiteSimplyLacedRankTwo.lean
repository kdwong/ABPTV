import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteRootPlanes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteQuarterOperators

/-! # The petite rank-two criterion for simply laced root systems -/

noncomputable section

open RootPairing
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
  [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N)
  [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]

omit [Fintype ι] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] in
private theorem ofIdx_opposite (i : ι) :
    weylGroup.ofIdx P (P.reflectionPerm i i) = weylGroup.ofIdx P i := by
  have h := weylGroup.ofIdx_weylGroupToPerm_eq_conj P (weylGroup.ofIdx P i) i
  rw [weylGroupToPerm_ofIdx_apply, mul_assoc, mul_inv_cancel, mul_one] at h
  exact h

omit [P.IsRootSystem] [P.IsReduced] in
/-- In a root system with equal lengths, an odd Cartan integer occurs
precisely for an independent pair with nonzero pairing.

Blueprint: unitary_shimura.petite_rank_two_relations
-/
theorem not_even_pairingIn_iff_areAdjacentRoots (B : P.InvariantForm)
    (hlen : ∀ i j, B.form (P.root i) (P.root i) = B.form (P.root j) (P.root j))
    (i j : ι) : ¬ Even (P.pairingIn ℤ j i) ↔ AreAdjacentRoots P i j := by
  have hc := P.pairingIn_pairingIn_mem_set_of_length_eq (hlen i j)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hc
  unfold AreAdjacentRoots
  rw [P.linearIndependent_iff_coxeterWeightIn_ne_four ℤ, RootPairing.coxeterWeightIn,
    ← P.algebraMap_pairingIn ℤ]
  change ¬ Even (P.pairingIn ℤ j i) ↔
    P.pairingIn ℤ i j * P.pairingIn ℤ j i ≠ 4 ∧ (↑(P.pairingIn ℤ i j) : ℝ) ≠ 0
  rcases hc with h | h | h | h | h <;> rcases h with ⟨hi, hj⟩ <;> norm_num [hi, hj]

omit [P.IsRootSystem] [P.IsReduced] in
/-- An embedded G₂ subsystem cannot occur in a root system with equal
root lengths.

Blueprint: unitary_shimura.petite_rank_two_relations
-/
theorem isEmpty_embeddedG2_of_equal_rootLengths (B : P.InvariantForm)
    (hlen : ∀ i j, B.form (P.root i) (P.root i) = B.form (P.root j) (P.root j)) :
    IsEmpty P.EmbeddedG2 := by
  refine ⟨fun S ↦ ?_⟩
  have h := P.pairingIn_pairingIn_mem_set_of_length_eq (hlen S.long S.short)
  rw [S.pairingIn_long_short] at h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  omega

omit [P.IsRootSystem] [P.IsReduced] in
/-- In an equal-length root system an odd Cartan integer is either one or
minus one, and the corresponding reflections satisfy the length-three
braid relation.

Blueprint: unitary_shimura.petite_rank_two_relations
-/
theorem weylGroup_braid_of_odd_pairingIn (B : P.InvariantForm)
    (hlen : ∀ i j, B.form (P.root i) (P.root i) = B.form (P.root j) (P.root j))
    (i j : ι) (hodd : ¬ Even (P.pairingIn ℤ j i)) :
    weylGroup.ofIdx P i * weylGroup.ofIdx P j * weylGroup.ofIdx P i =
      weylGroup.ofIdx P j * weylGroup.ofIdx P i * weylGroup.ofIdx P j := by
  have h := P.pairingIn_pairingIn_mem_set_of_length_eq (hlen i j)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  have hp : (P.pairingIn ℤ i j = -1 ∧ P.pairingIn ℤ j i = -1) ∨
      (P.pairingIn ℤ i j = 1 ∧ P.pairingIn ℤ j i = 1) := by
    rw [Int.even_iff] at hodd
    omega
  suffices hneg : ∀ u v, P.pairingIn ℤ u v = -1 → P.pairingIn ℤ v u = -1 →
      weylGroup.ofIdx P u * weylGroup.ofIdx P v * weylGroup.ofIdx P u =
        weylGroup.ofIdx P v * weylGroup.ofIdx P u * weylGroup.ofIdx P v by
    rcases hp with ⟨hij, hji⟩ | ⟨hij, hji⟩
    · exact hneg i j hij hji
    · have h := hneg i (P.reflectionPerm j j)
          (by rw [P.pairingIn_reflectionPerm_self_right, hij])
          (by rw [P.pairingIn_reflectionPerm_self_left, hji])
      rwa [ofIdx_opposite] at h
  intro u v huv hvu
  have hu : P.pairing u v = -1 := by
    rw [← P.algebraMap_pairingIn ℤ, huv]
    norm_num
  have hv : P.pairing v u = -1 := by
    rw [← P.algebraMap_pairingIn ℤ, hvu]
    norm_num
  exact weylGroup_braid_of_pairing_eq_neg_one P u v hu hv

omit [P.IsRootSystem] [P.IsReduced] in
/-- For equal root lengths, the root-pair sign criterion on a tensor
representation applies to either sign of an odd Cartan integer.

Blueprint: unitary_shimura.petite_rank_two_relations
-/
theorem petite_compact_rankTwo_relation_iff_of_odd_pairingIn {E F : Type*}
    [FiniteDimensional ℝ M] [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] [Nontrivial F]
    (B : P.InvariantForm)
    (hlen : ∀ i j, B.form (P.root i) (P.root i) = B.form (P.root j) (P.root j))
    (σ : Representation ℂ P.weylGroup E) (i j : ι) (hodd : ¬ Even (P.pairingIn ℤ j i))
    (a b : Module.End ℂ F) (haa : a * a = -1) (hbb : b * b = -1) (hab : a * b = -(b * a)) :
    let x := a.lTensor E * ((σ (weylGroup.ofIdx P i)).rTensor F - (1 / 2 : ℂ) • 1)
    let y := b.lTensor E * ((σ (weylGroup.ofIdx P j)).rTensor F - (1 / 2 : ℂ) • 1)
    ⁅x, ⁅x, y⁆⁆ + y = 0 ↔ ¬ ContainsRootPairSign P σ i j :=
  petite_compact_rankTwo_relation_iff_of_braid P σ i j
    (weylGroup_braid_of_odd_pairingIn P B hlen i j hodd) a b haa hbb hab

end Langlands.RealCoveringGroups
