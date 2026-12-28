import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.BlockInversions

/-! # Length additivity from nested inversion sets -/

noncomputable section

open RootPairing TauCeti

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

omit [Fintype ι] [P.IsCrystallographic] [P.IsReduced] in
/-- Pulling a new inversion forward by the previous partial product.

Blueprint: unitary_shimura.nested_inversions
-/
theorem inversions_of_nested (v u : P.weylGroup)
    (h : inversions P b u ⊆ inversions P b (v*u)) :
    inversions P b v = P.weylGroupToPerm u '' (inversions P b (v*u) \ inversions P b u) := by
  let := P.indexNeg
  ext j
  obtain ⟨i,rfl⟩ := (P.weylGroupToPerm u).surjective j
  have hmem (S : Set ι) : P.weylGroupToPerm u i ∈ P.weylGroupToPerm u '' S ↔ i ∈ S := by
    refine ⟨?_,fun hi ↦ ⟨i,hi,rfl⟩⟩
    rintro ⟨k,hk,he⟩
    exact (P.weylGroupToPerm u).injective he ▸ hk
  rw [hmem,
    Set.mem_sdiff,mem_inversions,mem_inversions,mem_inversions,map_mul,_root_.Equiv.Perm.mul_apply]
  constructor
  · rintro ⟨hp,hn⟩
    have hi : b.IsPos i := by
      by_contra hs
      have hx : -i ∈ inversions P b u := by
        rw [mem_inversions,P.weylGroupToPerm_neg,Base.IsPos.neg_iff_not,Base.IsPos.neg_iff_not]
        exact ⟨hs,not_not.mpr hp⟩
      have he := ((mem_inversions P b (v*u) _).mp (h hx)).2
      rw [P.weylGroupToPerm_neg,Base.IsPos.neg_iff_not,map_mul,_root_.Equiv.Perm.mul_apply] at he
      exact he hn
    exact ⟨⟨hi,hn⟩,fun e ↦ e.2 hp⟩
  · rintro ⟨⟨hi,hn⟩,he⟩
    exact ⟨not_not.mp (fun hs ↦ he ⟨hi,hs⟩),hn⟩

/-- Length additivity is equivalent to nesting of the two inversion sets.

Blueprint: unitary_shimura.nested_inversions
-/
theorem length_additive_iff_nested (v u : P.weylGroup) :
    (inversions P b (v*u)).ncard = (inversions P b v).ncard + (inversions P b u).ncard ↔
      inversions P b u ⊆ inversions P b (v*u) := by
  refine ⟨inversion_subset_of_length_additive P b v u,fun h ↦ ?_⟩
  rw [inversions_of_nested P b v u h,Set.ncard_image_of_injective _
    (P.weylGroupToPerm u).injective,Set.ncard_sdiff_add_ncard_of_subset h]

/-- Nesting at all intermediate products suffices for the sum of lengths.

Blueprint: unitary_shimura.nested_inversions
-/
theorem block_length_of_nested (w v : ℕ → P.weylGroup) (h₀ : w 0 = 1) (n : ℕ)
    (hm : ∀ i < n, w (i+1) = v i * w i)
    (hi : ∀ i < n, inversions P b (w i) ⊆ inversions P b (w (i+1))) :
    (inversions P b (w n)).ncard = ∑ i ∈ Finset.range n, (inversions P b (v i)).ncard := by
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    have h := hi n (Nat.lt_succ_self _)
    rw [hm n (Nat.lt_succ_self _)] at h ⊢
    rw [(length_additive_iff_nested P b _ _).mpr h, Finset.sum_range_succ,add_comm]
    rw [ih (fun i hi ↦ hm i (Nat.lt_succ_of_lt hi)) (fun i h ↦ hi i (Nat.lt_succ_of_lt h))]

end Langlands.RealCoveringGroups.StandardIntegral
