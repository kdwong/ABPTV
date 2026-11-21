import LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterConjugation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATriangularOrthogonalFactors

/-! # The Levi projection of the type A matrix parabolic

Home entry: §12, the type A matrix parabolic.
-/

noncomputable section

open Matrix

namespace Langlands.RealCoveringGroups

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "G" => Matrix.GeneralLinearGroup J ℝ
local notation "Mat" => Matrix J J ℝ
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "P[" m "]" => cocharacterMatrixStabilizer (B := ℝ) (m)

/-- The Levi subgroup is the intersection of the stabilizers of the
cocharacter filtration and its opposite.

Blueprint: unitary_shimura.type_a_parabolic_levi_retraction
-/
def typeAParabolicLeviSubgroup (m : J → ℤ) : Subgroup G :=
  P[m] ⊓ P[fun i ↦ -m i]

local notation "L[" m "]" => typeAParabolicLeviSubgroup (m)

private theorem mem_typeAParabolicLeviSubgroup (m : J → ℤ) (g : G) :
    g ∈ L[m] ↔ ∀ i j : J, m i ≠ m j → (g : Mat) i j = 0 := by
  change ((g : Mat).BlockTriangular (fun i ↦ -m i) ∧
    (g : Mat).BlockTriangular (fun i ↦ -(-m i))) ↔ _
  constructor
  · rintro ⟨h, h'⟩ i j hij
    rcases lt_or_gt_of_ne hij with he | he
    · exact h (neg_lt_neg he)
    · exact h' (by simpa only [neg_neg] using he)
  · intro h
    refine ⟨fun i j hij ↦ h i j ?_, fun i j hij ↦ h i j ?_⟩
    · exact fun he ↦ (lt_irrefl _) (by simpa only [he] using hij)
    · exact fun he ↦ (lt_irrefl _) (by simpa only [he] using hij)

private abbrev leviSpecialization (m : J → ℤ) : P[m] →* G :=
  (GeneralLinearGroup.map (Polynomial.evalRingHom 0)).comp (cocharacterConjugationFamily m)

/-- Specialization at zero retains the equal-weight blocks and gives a
homomorphism from the parabolic to its Levi subgroup.

Blueprint: unitary_shimura.type_a_parabolic_levi_retraction
-/
def typeAParabolicLeviRetraction (m : J → ℤ) : P[m] →* L[m] :=
  (leviSpecialization m).codRestrict L[m] fun g ↦
    (mem_typeAParabolicLeviSubgroup m _).mpr fun i j hij ↦
      (cocharacterConjugationFamily_eval_zero m g i j).trans (if_neg hij)

@[simp]
theorem typeAParabolicLeviRetraction_apply (m : J → ℤ) (g : P[m]) (i j : J) :
    ((typeAParabolicLeviRetraction m g).val : Mat) i j =
      if m i = m j then (g.val : Mat) i j else 0 :=
  cocharacterConjugationFamily_eval_zero m g i j

private theorem typeAParabolicLeviSubgroup_le (m : J → ℤ) : L[m] ≤ P[m] :=
  inf_le_left

/-- The projection restricts to the identity on the Levi subgroup.

Blueprint: unitary_shimura.type_a_parabolic_levi_retraction
-/
theorem typeAParabolicLeviRetraction_comp_inclusion (m : J → ℤ) :
    (typeAParabolicLeviRetraction m).comp
      (Subgroup.inclusion (typeAParabolicLeviSubgroup_le m)) = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro g
  apply Subtype.ext
  apply Units.ext
  apply Matrix.ext
  intro i j
  change ((typeAParabolicLeviRetraction m
    (Subgroup.inclusion (typeAParabolicLeviSubgroup_le m) g)).val : Mat) i j =
      (g.val : Mat) i j
  rw [typeAParabolicLeviRetraction_apply]
  by_cases h : m i = m j
  · exact if_pos h
  · rw [if_neg h]
    exact ((mem_typeAParabolicLeviSubgroup m _).mp g.property i j h).symm

/-- The compact intersection of the matrix parabolic is the compact
intersection of its Levi subgroup.

Blueprint: unitary_shimura.type_a_parabolic_levi_retraction
-/
theorem typeAParabolic_inf_orthogonal_eq_levi_inf (m : J → ℤ) :
    P[m] ⊓ K = L[m] ⊓ K := by
  ext g
  change (g ∈ P[m] ∧ g ∈ K) ↔ (g ∈ L[m] ∧ g ∈ K)
  refine ⟨?_, fun h ↦ ⟨typeAParabolicLeviSubgroup_le m h.1, h.2⟩⟩
  rintro ⟨hg, hk⟩
  have hw := (mem_typeAGeneralLinearOrthogonalSubgroup g).mp hk
  have htranspose : ((g⁻¹ : G) : Mat) = (g : Mat)ᵀ :=
    Units.inv_eq_of_mul_eq_one_left ((Matrix.mem_orthogonalGroup_iff' J ℝ).mp hw)
  have hginv : (g⁻¹ : G) ∈ P[m] := (P[m]).inv_mem hg
  refine ⟨(mem_typeAParabolicLeviSubgroup m g).mpr ?_, hk⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hg (neg_lt_neg h)
  · have h₀ : ((g⁻¹ : G) : Mat) j i = 0 := hginv (neg_lt_neg h)
    rw [htranspose, transpose_apply] at h₀
    exact h₀

section Ordered

variable {m : J → ℤ}

local notation "B" => typeAUpperTriangularSubgroup J

/-- An antitone cocharacter weight function orders the parabolic so
that it contains the original upper triangular subgroup.

Blueprint: unitary_shimura.type_a_parabolic_levi_retraction
-/
theorem typeAUpperTriangular_le_parabolic (hm : Antitone m) : B ≤ P[m] := by
  intro g hg
  change (g : Mat).IsUpperTriangular at hg
  change (g : Mat).BlockTriangular (fun i ↦ -m i)
  intro i j hij
  exact hg (lt_of_not_ge (fun h ↦ (not_lt_of_ge (neg_le_neg (hm h))) hij))

/-- The Levi projection sends the Borel onto its intersection with the
Levi.

Blueprint: unitary_shimura.type_a_parabolic_levi_retraction
-/
theorem range_typeAParabolicLeviRetraction_comp_borel (hm : Antitone m) :
    ((L[m]).subtype.comp ((typeAParabolicLeviRetraction m).comp
      (Subgroup.inclusion (typeAUpperTriangular_le_parabolic hm)))).range = B ⊓ L[m] := by
  ext g
  constructor
  · rintro ⟨b, rfl⟩
    let x := typeAParabolicLeviRetraction m (Subgroup.inclusion (typeAUpperTriangular_le_parabolic hm) b)
    change (x.val : G) ∈ B ∧ (x.val : G) ∈ L[m]
    refine ⟨?_, x.property⟩
    change (x.val : Mat).IsUpperTriangular
    intro i j hij
    change ((typeAParabolicLeviRetraction m
      (Subgroup.inclusion (typeAUpperTriangular_le_parabolic hm) b)).val : Mat) i j = 0
    rw [typeAParabolicLeviRetraction_apply]
    split
    · exact b.property hij
    · rfl
  · rintro ⟨hB, hL⟩
    let b : B := ⟨g, hB⟩
    let l : L[m] := ⟨g, hL⟩
    have h₀ := DFunLike.congr_fun (typeAParabolicLeviRetraction_comp_inclusion m) l
    exact ⟨b, congrArg Subtype.val h₀⟩

/-- The original Borel is the inverse image of its intersection with
the Levi subgroup.

Blueprint: unitary_shimura.type_a_parabolic_levi_retraction
-/
theorem comap_typeAParabolicLeviRetraction_borel_eq (hm : Antitone m) :
    ((B).comap (L[m]).subtype).comap (typeAParabolicLeviRetraction m) =
      (B).comap (P[m]).subtype := by
  ext g
  change ((typeAParabolicLeviRetraction m g).val : Mat).IsUpperTriangular ↔
    (g.val : Mat).IsUpperTriangular
  constructor
  · intro h i j hij
    by_cases he : m i = m j
    · have h₀ := h hij
      rw [typeAParabolicLeviRetraction_apply, if_pos he] at h₀
      exact h₀
    · exact g.property (neg_lt_neg (lt_of_le_of_ne (hm (le_of_lt hij)) he))
  · intro h i j hij
    rw [typeAParabolicLeviRetraction_apply]
    split
    · exact h hij
    · rfl

/-- The original triangular–orthogonal factors also give factors in an
ordered parabolic and the full orthogonal subgroup.

Blueprint: unitary_shimura.type_a_parabolic_levi_retraction
-/
theorem exists_typeAParabolicOrthogonalFactors (hm : Antitone m) (g : G) :
    ∃ p : P[m], ∃ k : K, (p : G) * (k : G) = g := by
  obtain ⟨b, k, _, _, h⟩ := exists_typeATriangularOrthogonalFactors (J := J)
  exact ⟨⟨b g, typeAUpperTriangular_le_parabolic hm (h g).1⟩,
    ⟨k g, (h g).2.1⟩, (h g).2.2⟩

/-- Restricting triangular–orthogonal factorization to the Levi subgroup
gives factors in its Borel and its compact subgroup.

Blueprint: unitary_shimura.type_a_parabolic_levi_retraction
-/
theorem exists_typeALeviTriangularOrthogonalFactors (hm : Antitone m) (g : L[m]) :
    ∃ b : (B).comap (L[m]).subtype, ∃ k : (K).comap (L[m]).subtype,
      (b : L[m]) * (k : L[m]) = g := by
  obtain ⟨b, k, _, _, h⟩ := exists_typeATriangularOrthogonalFactors (J := J)
  obtain ⟨hB, hK, hprod⟩ := h g.val
  have hk : k g.val = (b g.val)⁻¹ * g.val := by
    simpa only [inv_mul_cancel_left] using congrArg ((b g.val)⁻¹ * ·) hprod
  have hkP : k g.val ∈ P[m] := by
    rw [hk]
    exact (P[m]).mul_mem ((P[m]).inv_mem (typeAUpperTriangular_le_parabolic hm hB))
      (typeAParabolicLeviSubgroup_le m g.property)
  have hkL : k g.val ∈ L[m] := by
    have hmem : k g.val ∈ P[m] ⊓ K := ⟨hkP, hK⟩
    rw [typeAParabolic_inf_orthogonal_eq_levi_inf] at hmem
    exact hmem.1
  have hb : b g.val = g.val * (k g.val)⁻¹ := by
    simpa only [mul_inv_cancel_right] using congrArg (· * (k g.val)⁻¹) hprod
  have hbL : b g.val ∈ L[m] := by
    rw [hb]
    exact (L[m]).mul_mem g.property ((L[m]).inv_mem hkL)
  exact ⟨⟨⟨b g.val, hbL⟩, hB⟩, ⟨⟨k g.val, hkL⟩, hK⟩, Subtype.ext hprod⟩

end Ordered

end Langlands.RealCoveringGroups
