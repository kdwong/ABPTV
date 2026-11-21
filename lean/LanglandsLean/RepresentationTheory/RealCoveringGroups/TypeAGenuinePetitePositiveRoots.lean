import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicRootSpaces
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteWeights

/-! # Positive-root shifts for the paired orthogonal coordinates -/

noncomputable section

open Matrix

namespace Langlands.RealCoveringGroups

variable {J : Type*} [Fintype J] [DecidableEq J] {r : ℕ}
  {opp : J → J} (ho : Function.Involutive opp) (p : Fin r ↪ J)

/-- The value at the $j$th paired matrix coordinate of the $i$th
diagonal generator. -/
def typeAPairedCoordinate (p : Fin r ↪ J) (i : Fin r) (j : J) : ℤ :=
  (if j = p i then 1 else 0) - (if j = opp (p i) then 1 else 0)

local notation "pairedCoordinate" => typeAPairedCoordinate (opp := opp)

include ho in
private theorem pairedCoordinate_opposite (i : Fin r) (j : J) :
    pairedCoordinate p i (opp j) = -pairedCoordinate p i j := by
  have he : opp j = p i ↔ j = opp (p i) := ⟨fun h ↦ by rw [← h, ho], fun h ↦ by rw [h, ho]⟩
  simp only [typeAPairedCoordinate, he, ho.injective.eq_iff]
  omega

variable {h : J → ℝ} (hh : ∀ j, h (opp j) = -h j)
  (hpos : ∀ i, 0 < h (p i))

include hh hpos in
private theorem pairedCoordinate_positive (i l : Fin r) :
    pairedCoordinate p i (p l) = if i = l then 1 else 0 := by
  have hne : p l ≠ opp (p i) := by
    intro he
    have hz := congrArg h he
    rw [hh] at hz
    linarith [hpos i, hpos l]
  simp [typeAPairedCoordinate, hne, p.injective.eq_iff, eq_comm]

include ho in
private theorem pairedCoordinate_fixed (i : Fin r) {j : J} (hj : opp j = j) :
    pairedCoordinate p i j = 0 := by
  have he := pairedCoordinate_opposite ho p i j
  rw [hj] at he
  omega

/-- On the doubled paired torus basis the root vector indexed by
$(u,v)$ has the coordinate shift twice the difference of their signed
coordinate functions. -/
theorem lie_doubled_pairedDiagonal_rootVector (i : Fin r) (u v : J) :
    ⁅(2 : ℂ) • orthogonalPairingRootVector opp ho (p i) (p i),
      orthogonalPairingRootVector opp ho u v⁆ =
      ((2 * (pairedCoordinate p i u - pairedCoordinate p i v) : ℤ) : ℂ) •
        orthogonalPairingRootVector opp ho u v := by
  let a (j : J) : ℂ := (pairedCoordinate p i j : ℂ)
  have ha (j : J) : a (opp j) = -a j := by simp [a, pairedCoordinate_opposite ho]
  have hd : orthogonalPairingRootVector opp ho (p i) (p i) =
      orthogonalPairingDiagonal opp ho a ha := by
    apply Subtype.ext
    rw [orthogonalPairingRootVector_eq_diagonal]
    congr 1
    funext j
    by_cases hj : j = opp (p i) <;> by_cases hk : j = p i <;>
      simp only [a, typeAPairedCoordinate, hj, hk, if_true, if_false,
        Int.cast_sub, Int.cast_one, Int.cast_zero] <;> split_ifs <;> norm_num
  rw [hd, smul_lie, lie_orthogonalPairingDiagonal_rootVector, smul_smul]
  push_cast
  rfl

include ho hh hpos in
/-- In the chosen positive system the first nonzero coordinate of a
nonzero positive root is positive. In even dimension it precedes the
last plane. -/
theorem exists_first_positive_pairedRootCoordinate (evenDimension : Bool)
    (hinj : Function.Injective h) (hsurj : ∀ j, 0 < h j → ∃ i, p i = j)
    (hanti : StrictAnti (h ∘ p)) (heven : evenDimension = true → ∀ j, opp j ≠ j)
    (u v : J) (huv : h v < h u) (hn : u ≠ opp v) :
    ∃ j : Fin r, (evenDimension = true → j.val + 1 < r) ∧
      (∀ i : Fin r, i < j → pairedCoordinate p i u - pairedCoordinate p i v = 0) ∧
      0 < pairedCoordinate p j u - pairedCoordinate p j v := by
  have hc (x : J) : (∃ a, x = p a) ∨ (∃ a, x = opp (p a)) ∨ opp x = x := by
    rcases lt_trichotomy (h x) 0 with hx | hx | hx
    · obtain ⟨a, ha⟩ := hsurj (opp x) (by rw [hh]; linarith)
      exact Or.inr (Or.inl ⟨a, by rw [ha, ho]⟩)
    · exact Or.inr (Or.inr (hinj (by rw [hh, hx, neg_zero])))
    · obtain ⟨a, rfl⟩ := hsurj x hx
      exact Or.inl ⟨a, rfl⟩
  have hneg (a : Fin r) : h (opp (p a)) < 0 := by rw [hh]; exact neg_neg_of_pos (hpos a)
  have hzero (x : J) (hx : opp x = x) : h x = 0 := by
    have he := hh x
    rw [hx] at he
    linarith
  have hfirst (a b : Fin r) (hab : a < b) : a.val + 1 < r := by
    have hb := b.isLt
    omega
  have hpv (i a : Fin r) := pairedCoordinate_positive p hh hpos i a
  have hnv (i a : Fin r) :
      pairedCoordinate p i (opp (p a)) = -(if i = a then 1 else 0) := by
    rw [pairedCoordinate_opposite ho, hpv]
  rcases hc u with ⟨a, rfl⟩ | ⟨a, rfl⟩ | hu
  · rcases hc v with ⟨b, rfl⟩ | ⟨b, rfl⟩ | hv
    · have hab : a < b := hanti.lt_iff_gt.mp huv
      refine ⟨a, fun _ ↦ hfirst a b hab, ?_, ?_⟩
      · intro i hi
        rw [hpv, hpv, if_neg hi.ne, if_neg (hi.trans hab).ne, sub_zero]
      · rw [hpv, hpv, if_pos rfl, if_neg hab.ne]
        norm_num
    · have hab : a ≠ b := fun e ↦ hn (by rw [e, ho])
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine ⟨a, fun _ ↦ hfirst a b hlt, ?_, ?_⟩
        · intro i hi
          rw [hpv, hnv, if_neg hi.ne, if_neg (hi.trans hlt).ne]
          norm_num
        · rw [hpv, hnv, if_pos rfl, if_neg hlt.ne]
          norm_num
      · refine ⟨b, fun _ ↦ hfirst b a hgt, ?_, ?_⟩
        · intro i hi
          rw [hpv, hnv, if_neg (hi.trans hgt).ne, if_neg hi.ne]
          norm_num
        · rw [hpv, hnv, if_neg hgt.ne, if_pos rfl]
          norm_num
    · refine ⟨a, fun e ↦ (heven e v hv).elim, ?_, ?_⟩
      · intro i hi
        rw [hpv, if_neg hi.ne, pairedCoordinate_fixed ho p i hv, sub_zero]
      · rw [hpv, if_pos rfl, pairedCoordinate_fixed ho p a hv]
        norm_num
  · rcases hc v with ⟨b, rfl⟩ | ⟨b, rfl⟩ | hv
    · linarith [hneg a, hpos b]
    · have hba : b < a := by
        apply hanti.lt_iff_gt.mp
        change h (p a) < h (p b)
        rw [hh, hh] at huv
        linarith
      refine ⟨b, fun _ ↦ hfirst b a hba, ?_, ?_⟩
      · intro i hi
        rw [hnv, hnv, if_neg (hi.trans hba).ne, if_neg hi.ne]
        norm_num
      · rw [hnv, hnv, if_neg hba.ne, if_pos rfl]
        norm_num
    · linarith [hneg a, hzero v hv]
  · rcases hc v with ⟨b, rfl⟩ | ⟨b, rfl⟩ | hv
    · linarith [hzero u hu, hpos b]
    · refine ⟨b, fun e ↦ (heven e u hu).elim, ?_, ?_⟩
      · intro i hi
        rw [pairedCoordinate_fixed ho p i hu, hnv, if_neg hi.ne]
        norm_num
      · rw [pairedCoordinate_fixed ho p b hu, hnv, if_pos rfl]
        norm_num
    · linarith [hzero u hu, hzero v hv]

end Langlands.RealCoveringGroups
