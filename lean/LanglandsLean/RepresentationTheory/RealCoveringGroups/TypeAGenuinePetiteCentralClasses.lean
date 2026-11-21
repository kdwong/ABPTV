import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralCharacterExtensionCount
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralCharacterClasses

/-! # The inducing characters and the signs of the spin representations -/

noncomputable section

open CategoryTheory
open scoped MonoidAlgebra

namespace Langlands.RealCoveringGroups

/-- The isomorphism classes of irreducible genuine representations of a
finite double cover of an abelian group. -/
abbrev GenuineFiniteCartanClasses {D M : Type*} [Group D] [Group M]
    (C : RealCoveringGroup.AlgebraicDoubleCover D M) :=
  Quotient (isIsomorphicSetoid
    (show ObjectProperty (FDRep ℂ M) from fun δ ↦
      Representation.IsIrreducible δ.ρ ∧ C.IsGenuine δ.ρ).FullSubcategory)

/-- The genuine central characters of the finite Cartan. -/
abbrev GenuineFiniteCartanCharacters {D M : Type*} [Group D] [Group M]
    (C : RealCoveringGroup.AlgebraicDoubleCover D M) :=
  {χ : Subgroup.center M →* ℂˣ // (χ ⟨C.z, z_mem_center C⟩ : ℂ) = -1}

private theorem genuine_centralCharacter_spec {D M : Type*} [Group D] [Group M]
    (C : RealCoveringGroup.AlgebraicDoubleCover D M) (δ : FDRep ℂ M) :
    (Representation.IsIrreducible δ.ρ ∧ C.IsGenuine δ.ρ) ↔
      Representation.IsIrreducible δ.ρ ∧
        ∃ χ : GenuineFiniteCartanCharacters C, HasCentralCharacter δ.ρ χ.val := by
  constructor
  · rintro ⟨hi, hg⟩
    letI : Representation.IsIrreducible δ.ρ := hi
    letI : Nontrivial (Representation.asModule δ.ρ) := IsSimpleModule.nontrivial ℂ[M] _
    letI : Nontrivial δ := (Representation.asModuleEquiv δ.ρ).symm.toEquiv.nontrivial
    obtain ⟨χ, hχ⟩ := exists_has_central_character_of_irreducible δ.ρ
    obtain ⟨v, hv⟩ := exists_ne (0 : δ)
    refine ⟨hi, ⟨χ, ?_⟩, hχ⟩
    apply smul_left_injective ℂ hv
    exact (hχ ⟨C.z, z_mem_center C⟩ v).symm.trans (by simpa using hg v)
  · rintro ⟨hi, χ, hχ⟩
    exact ⟨hi, is_genuine_of_has_central_character C hχ χ.property⟩

/-- A genuine finite Cartan type is determined by its central character. -/
def genuineFiniteCartanClassCentralCharacter {D M : Type*} [CommGroup D] [Group M]
    (C : RealCoveringGroup.AlgebraicDoubleCover D M) [(Subgroup.center M).FiniteIndex] :
    GenuineFiniteCartanClasses C ≃ GenuineFiniteCartanCharacters C :=
  centralCharacterEquiv C _ _ (fun _ h ↦ h) (genuine_centralCharacter_spec C)

/-- The character attached to a class gives the scalar action on every
representative of the class. -/
theorem genuineFiniteCartanClassCentralCharacter_spec {D M : Type*} [CommGroup D] [Group M]
    (C : RealCoveringGroup.AlgebraicDoubleCover D M) [(Subgroup.center M).FiniteIndex]
    (δ : FDRep ℂ M) (hi : Representation.IsIrreducible δ.ρ) (hg : C.IsGenuine δ.ρ) :
    HasCentralCharacter δ.ρ
      (genuineFiniteCartanClassCentralCharacter C (Quotient.mk _ ⟨δ, hi, hg⟩)).val :=
  centralCharacterEquiv_hasCentralCharacter C _ _ (fun _ h ↦ h)
    (genuine_centralCharacter_spec C) ⟨δ, hi, hg⟩

private theorem exists_character_value_neg_one {Z : Type*} [CommGroup Z] [Finite Z]
    (z : Z) (hz : z ^ 2 = 1) (hne : z ≠ 1) :
    ∃ χ : Z →* ℂˣ, (χ z : ℂ) = -1 := by
  obtain ⟨χ, hχ, _⟩ := (exists_genuine_character_trivial_on_iff (⊥ : Subgroup Z) z hz).mpr
    (fun h ↦ hne (Subgroup.mem_bot.mp h))
  exact ⟨χ, hχ⟩

/-- A centre of order two has a unique genuine character. -/
theorem typeA_existsUnique_odd_genuine_central_character
    {Z : Type*} [CommGroup Z] [Finite Z] (z : Z)
    (hz : z ^ 2 = 1) (hne : z ≠ 1) (hZ : ∀ x : Z, x = 1 ∨ x = z) :
    ∃! χ : Z →* ℂˣ, (χ z : ℂ) = -1 := by
  obtain ⟨χ, hχ⟩ := exists_character_value_neg_one z hz hne
  refine ⟨χ, hχ, fun ψ hψ ↦ ?_⟩
  apply MonoidHom.ext
  intro x
  rcases hZ x with rfl | rfl
  · simp only [map_one]
  · exact Units.ext (hψ.trans hχ.symm)

/-- When the centre has the two additional lifts of negative identity,
its genuine characters are determined by either sign of the phase
$(-\mathrm i)^r$ on the product of the half rotations. -/
theorem typeA_existsUnique_even_genuine_central_character
    {Z : Type*} [CommGroup Z] [Finite Z] (z c : Z) (r : ℕ)
    (hz : z ^ 2 = 1) (hne : z ≠ 1) (hc₁ : c ≠ 1) (hcz : c ≠ z)
    (hc : c ^ 2 = z ^ r) (hZ : ∀ x : Z, x = 1 ∨ x = z ∨ x = c ∨ x = z * c)
    (negative : Bool) :
    ∃! χ : Z →* ℂˣ, (χ z : ℂ) = -1 ∧
      (χ c : ℂ) = (-Complex.I) ^ r * (if negative then -1 else 1) := by
  classical
  let q := QuotientGroup.mk' (Subgroup.zpowers z)
  have hqc : q c ≠ 1 := by
    intro h
    obtain ⟨k, hk⟩ := (QuotientGroup.eq_one_iff c).mp h
    change z ^ k = c at hk
    rw [zpow_eq_zpow_emod' k hz] at hk
    change z ^ (k % (2 : ℤ)) = c at hk
    have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hm with hm | hm
    · exact hc₁ (by simpa only [hm, zpow_zero] using hk.symm)
    · exact hcz (by simpa only [hm, zpow_one] using hk.symm)
  have hqz : q z = 1 := (QuotientGroup.eq_one_iff z).mpr (Subgroup.mem_zpowers z)
  have hq₂ : q c ^ 2 = 1 := by rw [← map_pow, hc, map_pow, hqz, one_pow]
  obtain ⟨ξ, hξ⟩ := exists_character_value_neg_one (q c) hq₂ hqc
  let ψ := ξ.comp q
  have hψz : ψ z = 1 := by change ξ (q z) = 1; rw [hqz, map_one]
  have hψc : (ψ c : ℂ) = -1 := hξ
  obtain ⟨χ, hχ⟩ := exists_character_value_neg_one z hz hne
  let A : ℂ := (-Complex.I) ^ r
  have hA : A ^ 2 = (-1 : ℂ) ^ r := by
    rw [show A = (-Complex.I) ^ r from rfl, ← pow_mul, Nat.mul_comm, pow_mul,
      show (-Complex.I) ^ 2 = -1 by rw [neg_sq, pow_two, Complex.I_mul_I]]
  have hχ₂ : (χ c : ℂ) ^ 2 = A ^ 2 := by
    rw [hA, ← Units.val_pow_eq_pow_val, ← map_pow, hc, map_pow,
      Units.val_pow_eq_pow_val, hχ]
  have hχc : (χ c : ℂ) = A ∨ (χ c : ℂ) = -A := by
    have h : ((χ c : ℂ) - A) * ((χ c : ℂ) + A) = 0 := by
      linear_combination hχ₂
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have htwisted : ((χ * ψ) z : ℂ) = -1 ∧ ((χ * ψ) c : ℂ) = -(χ c : ℂ) := by
    constructor
    · simp [hχ, hψz]
    · change (χ c : ℂ) * (ψ c : ℂ) = -(χ c : ℂ)
      rw [hψc, mul_neg_one]
  have hExist : ∃ η : Z →* ℂˣ, (η z : ℂ) = -1 ∧
      (η c : ℂ) = A * (if negative then -1 else 1) := by
    cases negative <;> rcases hχc with hp | hm
    · exact ⟨χ, hχ, by simpa using hp⟩
    · exact ⟨χ * ψ, htwisted.1, by rw [htwisted.2, hm, neg_neg]; simp⟩
    · exact ⟨χ * ψ, htwisted.1, by simp only [htwisted.2, hp, if_true, mul_neg_one]⟩
    · exact ⟨χ, hχ, by simpa using hm⟩
  obtain ⟨η, hηz, hηc⟩ := hExist
  refine ⟨η, ⟨hηz, hηc⟩, fun θ hθ ↦ ?_⟩
  have hz' : θ z = η z := Units.ext (hθ.1.trans hηz.symm)
  have hc' : θ c = η c := Units.ext (hθ.2.trans hηc.symm)
  apply MonoidHom.ext
  intro x
  rcases hZ x with rfl | rfl | rfl | rfl
  · simp only [map_one]
  · exact hz'
  · exact hc'
  · rw [map_mul, map_mul, hz', hc']

/-- A genuine character on the even-dimensional centre takes one of the
two prescribed values on the product of the half rotations. -/
theorem typeA_genuine_central_character_even_value
    {Z : Type*} [CommGroup Z] (z c : Z) (r : ℕ) (hc : c ^ 2 = z ^ r)
    (χ : Z →* ℂˣ) (hχ : (χ z : ℂ) = -1) :
    ∃ negative : Bool, (χ c : ℂ) = (-Complex.I) ^ r * (if negative then -1 else 1) := by
  let a : ℂ := (-Complex.I) ^ r
  have ha : a ^ 2 = (-1 : ℂ) ^ r := by
    rw [show a = (-Complex.I) ^ r from rfl, ← pow_mul, Nat.mul_comm, pow_mul,
      show (-Complex.I) ^ 2 = -1 by rw [neg_sq, pow_two, Complex.I_mul_I]]
  have hsq : (χ c : ℂ) ^ 2 = a ^ 2 := by
    rw [ha, ← Units.val_pow_eq_pow_val, ← map_pow, hc, map_pow,
      Units.val_pow_eq_pow_val, hχ]
  have h : ((χ c : ℂ) - a) * ((χ c : ℂ) + a) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp h with h | h
  · exact ⟨false, by simpa [a] using sub_eq_zero.mp h⟩
  · exact ⟨true, by simpa [a] using eq_neg_of_add_eq_zero_left h⟩

end Langlands.RealCoveringGroups
