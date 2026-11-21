import LanglandsLean.AlgebraicGroups.RootData.CanonicalCoordinateRootForm

/-! The long roots in the paired coordinates of a root system of type B. -/

noncomputable section

open Module Set RootPairing

namespace Langlands.RootData

variable {I V N : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup N] [Module ℝ N]

set_option backward.isDefEq.respectTransparency false in
/-- In standard type B coordinates the maximal roots are exactly the
signed sums of two distinct coordinate vectors. -/
theorem typeB_rootLength_maximal_iff_of_rootSetB
    {r : ℕ} (hr : 2 ≤ r)
    (P : RootPairing I ℝ V N) [P.IsRootSystem] [P.IsCrystallographic]
    (e : Basis (Fin r) ℝ V) (hroots : Set.range P.root = rootSetB e) (a : I) :
    (∀ b : I, (P.posRootForm ℤ).rootLength b ≤ (P.posRootForm ℤ).rootLength a) ↔
    ∃ (i j : Fin r), i ≠ j ∧ ∃ (s t : ℝ), (s = 1 ∨ s = -1) ∧
      (t = 1 ∨ t = -1) ∧ P.root a = s • e i + t • e j := by
  classical
  let : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  let B := P.posRootForm ℤ
  obtain ⟨c, hc, hf⟩ := exists_canonical_equal_orthogonal_coordinates_of_rootSetB P e hroots
  have hshort {b : I} {i : Fin r} {s : ℝ} (hs : s = 1 ∨ s = -1)
      (h : P.root b = s • e i) : (B.rootLength b : ℝ) = c := by
    change algebraMap ℤ ℝ (B.rootLength b) = c
    rw [B.algebraMap_rootLength, h]
    change (P.posRootForm ℤ).form (s • e i) (s • e i) = c
    rcases hs with rfl | rfl <;> simp [hf]
  have hlong {b : I} {i j : Fin r} (hij : i ≠ j) {s t : ℝ}
      (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
      (h : P.root b = s • e i + t • e j) : (B.rootLength b : ℝ) = 2 * c := by
    change algebraMap ℤ ℝ (B.rootLength b) = 2 * c
    rw [B.algebraMap_rootLength, h]
    change (P.posRootForm ℤ).form (s • e i + t • e j) (s • e i + t • e j) = 2 * c
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, hf, if_neg hij, if_neg hij.symm]
    simp only [if_true]
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> ring
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, by omega⟩
  have hij : i ≠ j := fun h ↦ (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
  have hx : e i + e j ∈ Set.range P.root := by
    rw [hroots]
    exact Or.inr ⟨i, j, hij, 1, 1, Or.inl rfl, Or.inl rfl, by simp⟩
  obtain ⟨b, hb⟩ := hx
  have hbl : (B.rootLength b : ℝ) = 2 * c :=
    hlong hij (Or.inl rfl) (Or.inl rfl) (by simpa using hb)
  have hcases (k : I) : P.root k ∈ rootSetB e :=
    hroots ▸ Set.mem_range_self k
  constructor
  · intro hm
    rcases hcases a with ⟨i', s, hs, hh⟩ | H
    · have hh' : (B.rootLength b : ℝ) ≤ (B.rootLength a : ℝ) := by exact_mod_cast hm b
      rw [hbl, hshort hs hh] at hh'
      linarith
    · exact H
  · rintro ⟨i', j', hij', s, t, hs, ht, h⟩ k
    have ha := hlong hij' hs ht h
    have hle : (B.rootLength k : ℝ) ≤ (B.rootLength a : ℝ) := by
      rw [ha]
      rcases hcases k with ⟨l, u, hu, hk⟩ | ⟨l, m, hlm, u, v, hu, hv, hk⟩
      · rw [hshort hu hk]
        linarith
      · rw [hlong hlm hu hv hk]
    exact_mod_cast hle

/-- A coordinate root has strictly smaller length than a long root. -/
theorem typeB_coordinate_root_not_maximal
    {r : ℕ} (hr : 2 ≤ r)
    (P : RootPairing I ℝ V N) [P.IsRootSystem] [P.IsCrystallographic]
    (e : Basis (Fin r) ℝ V) (hroots : Set.range P.root = rootSetB e) (a : I)
    (k : Fin r) (hk : P.root a = e k) :
    ¬ (∀ b : I, (P.posRootForm ℤ).rootLength b ≤ (P.posRootForm ℤ).rootLength a) := by
  intro h
  obtain ⟨i, j, hij, s, t, hs, ht, he⟩ :=
    (typeB_rootLength_maximal_iff_of_rootSetB hr P e hroots a).mp h
  rw [hk] at he
  by_cases hki : k = i
  · subst k
    have hx := congrArg (e.coord j) he
    have ht₀ : t ≠ 0 := by rcases ht with rfl | rfl <;> norm_num
    exact ht₀ (by simpa [Basis.coord_apply, hij, hij.symm, smul_eq_mul] using hx.symm)
  · have hx := congrArg (e.coord i) he
    have hs₀ : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    exact hs₀ (by simpa [Basis.coord_apply, hij, hij.symm, hki, Ne.symm hki, smul_eq_mul] using hx.symm)

end Langlands.RootData
