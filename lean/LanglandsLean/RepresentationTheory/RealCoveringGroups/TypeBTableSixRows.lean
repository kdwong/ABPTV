import LanglandsLean.RepresentationTheory.RealCoveringGroups.SignedWeylFamilies
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSpinTableSixStatement
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoRowRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TrivialSphericalPetiteType
import LanglandsLean.RepresentationTheory.RealCoveringGroups.QuotientRepresentationIrreducibility
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalWeylCartan

noncomputable section
open Representation

namespace Langlands.RealCoveringGroups
variable {n : ℕ}
local notation "J" => Fin (n + 1)
local notation "S" => SignedPermutation J

theorem typeB_table_specht (b : TypeASpinLabel n) (k : ℕ) (hk : 2*k ≤ n+1) :
    ∃ row : TypeBSpinTableSixRow n, row.inducingLabel = b ∧
      Nonempty (Representation.Equiv row.weylRepresentation.ρ (signedTwoRow n k)) := by
  have hk' : k < (n + 1) / 2 + 1 := by omega
  exact ⟨.singleFactor b ⟨k, hk'⟩, rfl, ⟨Representation.Equiv.refl _⟩⟩

theorem typeB_table_subset (b : TypeASpinLabel n) (d : ℕ) (hd : d ≤ n + 1) :
    ∃ row : TypeBSpinTableSixRow n, row.inducingLabel = b ∧
      ∃ f : IntertwiningMap (signedSubsetRepresentation (ι := J) d) row.weylRepresentation.ρ,
        Function.Injective f := by
  classical
  by_cases hzero : d = 0
  · subst d
    obtain ⟨row, hr, ⟨e⟩⟩ := typeB_table_specht b 0 (by omega)
    let j : (signedSubsetRepresentation (ι := J) 0).Equiv (signedTwoRow n 0) :=
      signedSubsetZeroEquivTrivial
    exact ⟨row, hr, (j.trans e.symm).toIntertwiningMap, (j.trans e.symm).injective⟩
  rcases Nat.even_or_odd (n + 1) with he | ho
  · by_cases h : d ≤ (n+1)/2
    · let ε := Bool.xor (decide (Odd d)) b.val
      have hb : (TypeBSpinTableSixRow.evenExterior he d ⟨by omega, h⟩ ε).inducingLabel = b := by
        apply Subtype.ext
        change Bool.xor (decide (Odd d)) (Bool.xor (decide (Odd d)) b.val) = b.val
        cases decide (Odd d) <;> cases b.val <;> rfl
      exact ⟨.evenExterior he d ⟨by omega, h⟩ ε, hb, IntertwiningMap.id _, fun _ _ h ↦ h⟩
    · let k := n + 2 - d
      have hk : 0 < k ∧ k ≤ (n+1)/2 := by
        rcases he with ⟨r, hr⟩
        dsimp [k]
        omega
      let ε := Bool.xor (decide (Odd (k+1))) b.val
      let row := TypeBSpinTableSixRow.evenExteriorOther he k hk ε
      have hb : row.inducingLabel = b := by
        apply Subtype.ext
        change Bool.xor (decide (Odd (k+1))) (Bool.xor (decide (Odd (k+1))) b.val) = b.val
        cases decide (Odd (k+1)) <;> cases b.val <;> rfl
      have hd' : n + 2 - k = d := by dsimp [k]; omega
      refine ⟨row, hb, ?_⟩
      change ∃ f : IntertwiningMap (signedSubsetRepresentation (ι := J) d)
        (signedSubsetRepresentation (ι := J) (n+2-k)), Function.Injective f
      rw [hd']
      exact ⟨IntertwiningMap.id _, fun _ _ h ↦ h⟩
  · have hb : b.val = false := by
      cases hb : b.val
      · rfl
      · obtain ⟨l, hl⟩ := b.property hb
        obtain ⟨r, hr⟩ := ho
        omega
    by_cases hsmall : d ≤ (n+1)/2
    · let row := TypeBSpinTableSixRow.oddExterior ho d ⟨by omega, hsmall⟩
      exact ⟨row, Subtype.ext hb.symm, IntertwiningMap.inl ℂ _ _, fun _ _ h ↦ congrArg Prod.fst h⟩
    by_cases hmid : d = (n+2)/2
    · subst d
      exact ⟨.oddMiddle ho false, Subtype.ext hb.symm, IntertwiningMap.id _, fun _ _ h ↦ h⟩
    let k := n + 2 - d
    have hk : 0 < k ∧ k ≤ (n+1)/2 := by
      rcases ho with ⟨r, hr⟩
      dsimp [k]
      omega
    let row := TypeBSpinTableSixRow.oddExterior ho k hk
    have hd' : n + 2 - k = d := by dsimp [k]; omega
    refine ⟨row, Subtype.ext hb.symm, ?_⟩
    change ∃ f : IntertwiningMap (signedSubsetRepresentation (ι := J) d)
      ((signedSubsetRepresentation (ι := J) k).prod
        (signedSubsetRepresentation (ι := J) (n+2-k))), Function.Injective f
    rw [hd']
    exact ⟨IntertwiningMap.inr ℂ _ _, fun _ _ h ↦ congrArg Prod.snd h⟩


end Langlands.RealCoveringGroups

