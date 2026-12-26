import LanglandsLean.RepresentationTheory.RealCoveringGroups.SignedPetiteConstituents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSpinTableSixStatement

/-! # The constituents of Table 6 for each fixed inducing type -/

noncomputable section

namespace Langlands.RealCoveringGroups

section
open Representation
open scoped MonoidAlgebra

section Constituents

variable {H U V X : Type*} [Group H] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  {ρ : Representation ℂ H U} {r : Representation ℂ H V} {s : Representation ℂ H X}

/-- An irreducible representation embeds in a sum of two representations
if and only if it embeds in one of the summands. -/
theorem irreducible_embeds_prod_iff [Representation.IsIrreducible ρ] :
    (∃ j : IntertwiningMap ρ (r.prod s), Function.Injective j) ↔
      (∃ j : IntertwiningMap ρ r, Function.Injective j) ∨
      (∃ j : IntertwiningMap ρ s, Function.Injective j) := by
  constructor
  · rintro ⟨j, hj⟩
    rcases Representation.IsIrreducible.injective_or_eq_zero ((IntertwiningMap.fst ℂ r s).comp j) with h | h
    · exact Or.inl ⟨_, h⟩
    · refine Or.inr ⟨(IntertwiningMap.snd ℂ r s).comp j, fun x y he ↦ hj (Prod.ext ?_ he)⟩
      have hz (z : U) : (j z).1 = 0 := DFunLike.congr_fun h z
      exact (hz x).trans (hz y).symm
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · exact ⟨(IntertwiningMap.inl ℂ r s).comp j, fun _ _ he ↦ hj (congrArg Prod.fst he)⟩
    · exact ⟨(IntertwiningMap.inr ℂ r s).comp j, fun _ _ he ↦ hj (congrArg Prod.snd he)⟩

end Constituents

variable {n : ℕ}
local notation "J" => Fin (n + 1)
local notation "S" => SignedPermutation J

theorem typeB_table_constituent {W U : Type*} [Group W] [AddCommGroup U] [Module ℂ U]
    (u : W ≃* S) (σ : Representation ℂ W U) [Representation.IsIrreducible σ]
    (row : TypeBSpinTableSixRow n)
    (h : ∃ f : IntertwiningMap σ (row.weylRepresentation.ρ.comp u.toMonoidHom),
      Function.Injective f) :
    (∃ d, d ≤ n + 1 ∧ Nonempty (σ.Equiv
      ((signedSubsetRepresentation (ι := J) d).comp u.toMonoidHom))) ∨
    (∃ k, 2 * k ≤ n + 1 ∧ Nonempty (σ.Equiv ((signedTwoRow n k).comp u.toMonoidHom))) := by
  have signed (k : ℕ) (hk : k ≤ n + 1)
      (h' : ∃ f : IntertwiningMap σ ((signedSubsetRepresentation (ι := J) k).comp u.toMonoidHom),
        Function.Injective f) :
      ∃ d, d ≤ n + 1 ∧ Nonempty (σ.Equiv
        ((signedSubsetRepresentation (ι := J) d).comp u.toMonoidHom)) := by
    letI := signedSubsetRepresentation_irreducible (ι := J) k (by simpa using hk)
    letI := (irreducible_comp_surjective_iff u.toMonoidHom u.surjective
      (signedSubsetRepresentation (ι := J) k)).mpr inferInstance
    exact ⟨k, hk, irreducible_embedding_iff_equiv.mp h'⟩
  cases row with
  | singleFactor b k =>
    have hk : 2*k.val ≤ n+1 := by have := k.isLt; omega
    letI := signedTwoRow_irreducible k.val hk
    letI := (irreducible_comp_surjective_iff u.toMonoidHom u.surjective
      (signedTwoRow n k.val)).mpr inferInstance
    exact Or.inr ⟨k.val, hk, irreducible_embedding_iff_equiv.mp h⟩
  | evenExterior he k hk ε => exact Or.inl (signed k (by omega) h)
  | evenExteriorOther he k hk ε => exact Or.inl (signed (n+2-k) (by omega) h)
  | oddExterior ho k hk =>
    apply Or.inl
    change ∃ f : IntertwiningMap σ
      (Representation.prod ((signedSubsetRepresentation (ι := J) k).comp u.toMonoidHom)
        ((signedSubsetRepresentation (ι := J) (n+2-k)).comp u.toMonoidHom)),
      Function.Injective f at h
    rcases irreducible_embeds_prod_iff.mp h with h | h
    · exact signed k (by omega) h
    · exact signed (n+2-k) (by omega) h
  | oddMiddle ho ε => exact Or.inl (signed ((n+2)/2) (by omega) h)
end

end Langlands.RealCoveringGroups
