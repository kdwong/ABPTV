import LanglandsLean.RepresentationTheory.HarishChandra.CentralCharacters.Semisimplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GenuineCharacter

/-!
# Genuine irreducible representations with a prescribed central character

For a double cover of an abelian group whose center has finite index, two genuine
irreducible complex representations with the same central character are isomorphic.
The square of the dimension of either representation is the index of the center.

## Knowledge base

The home node is `unitary_shimura.genuine_central_character_uniqueness`, in the topic
`RepresentationTheory.RealCoveringGroups`. These results assume the representations
are given. Existence and the decomposition of an induced representation are separate results.
-/

namespace Langlands.RealCoveringGroups

open scoped MonoidAlgebra

variable {G E V W : Type*} [CommGroup G] [Group E]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
variable (C : RealCoveringGroup.AlgebraicDoubleCover G E)
variable {ρ : Representation ℂ E V} {σ : Representation ℂ E W}
variable {χ : Subgroup.center E →* ℂˣ}

private theorem finrank_ne_zero_of_irreducible [Representation.IsIrreducible ρ] :
    Module.finrank ℂ V ≠ 0 := by
  have : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[E] ρ.asModule
  have : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  exact ne_of_gt Module.finrank_pos

/-- For genuine representations with the same central character and finite central
quotient, the dimension of the intertwining space times the index of the center
equals the product of the dimensions. -/
theorem finrank_intertwiningMap_mul_center_index [(Subgroup.center E).FiniteIndex]
    (hρ : C.IsGenuine ρ) (hρχ : HasCentralCharacter ρ χ)
    (hσχ : HasCentralCharacter σ χ) :
    Module.finrank ℂ (ρ.IntertwiningMap σ) * (Subgroup.center E).index =
      Module.finrank ℂ V * Module.finrank ℂ W := by
  classical
  let Q := E ⧸ Subgroup.center E
  let : Fintype Q := Fintype.ofFinite Q
  have hQ : (Nat.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let : Invertible (Nat.card Q : ℂ) := invertibleOfNonzero hQ
  let τ := linHomQuotient hρχ hσχ
  have hinv : τ.invariants = (Representation.linHom ρ σ).invariants :=
    invariants_linHomQuotient hρχ hσχ
  have htrace (g : E) : τ.character (g : Q) = ρ.character g⁻¹ * σ.character g :=
    Representation.char_linHom ρ σ g
  have hsum : ∑ q : Q, τ.character q = (Module.finrank ℂ V : ℂ) * Module.finrank ℂ W := by
    calc
      _ = τ.character 1 := by
        apply Finset.sum_eq_single 1
        · intro q _ hq
          obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
          rw [htrace, character_eq_zero_of_not_mem_center C ρ hρ (by
            intro hg
            exact hq (QuotientGroup.eq_one_iff g |>.mpr (inv_mem_iff.mp hg))), zero_mul]
        · simp
      _ = _ := by
        rw [← show ((1 : E) : Q) = 1 from rfl, htrace, inv_one,
          Representation.char_one, Representation.char_one]
  have havg := Representation.card_inv_mul_sum_char_eq_finrank τ
  rw [hsum, hinv, (Representation.invariantsEquivIntertwiningMap ρ σ).finrank_eq] at havg
  change (Nat.card Q : ℂ)⁻¹ * ((Module.finrank ℂ V : ℂ) * Module.finrank ℂ W) =
    (Module.finrank ℂ (ρ.IntertwiningMap σ) : ℂ) at havg
  have hc : (Module.finrank ℂ (ρ.IntertwiningMap σ) : ℂ) * (Nat.card Q : ℂ) =
      (Module.finrank ℂ V : ℂ) * Module.finrank ℂ W := by
    rw [← havg, mul_comm _ (Nat.card Q : ℂ), ← mul_assoc, mul_inv_cancel₀ hQ, one_mul]
  exact_mod_cast hc

variable [(Subgroup.center E).FiniteIndex]

/-- Two genuine irreducible complex representations of a double cover of an abelian
group with the same central character are isomorphic when the center has finite index. -/
theorem nonempty_equiv_of_genuine_central_character
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ]
    (hρ : C.IsGenuine ρ) (hρχ : HasCentralCharacter ρ χ)
    (hσχ : HasCentralCharacter σ χ) : Nonempty (Representation.Equiv ρ σ) := by
  by_contra h
  have : IsEmpty (ρ.Equiv σ) := ⟨fun e ↦ h ⟨e⟩⟩
  have hd := finrank_intertwiningMap_mul_center_index C hρ hρχ hσχ
  rw [Module.finrank_eq_zero_of_subsingleton, zero_mul] at hd
  exact mul_ne_zero (finrank_ne_zero_of_irreducible (ρ := ρ))
    (finrank_ne_zero_of_irreducible (ρ := σ)) hd.symm

/-- The square of the dimension of a genuine irreducible complex representation of a
double cover of an abelian group with finite central quotient is the index of the center. -/
theorem finrank_sq_eq_center_index [Representation.IsIrreducible ρ]
    (hρ : C.IsGenuine ρ) (hρχ : HasCentralCharacter ρ χ) :
    Module.finrank ℂ V ^ 2 = (Subgroup.center E).index := by
  simpa only [Representation.IsIrreducible.finrank_intertwiningMap_self, one_mul, pow_two]
    using (finrank_intertwiningMap_mul_center_index C hρ hρχ hρχ).symm

/-- Genuine irreducible representations of a double cover of an abelian group whose
center has finite index are determined by their central character. Their squared
dimension is the index of the center.

Blueprint: unitary_shimura.genuine_central_character_uniqueness
-/
theorem genuine_central_character_spec
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ]
    (hρ : C.IsGenuine ρ) (hρχ : HasCentralCharacter ρ χ)
    (hσχ : HasCentralCharacter σ χ) :
    Nonempty (Representation.Equiv ρ σ) ∧
      Module.finrank ℂ V ^ 2 = (Subgroup.center E).index :=
  ⟨nonempty_equiv_of_genuine_central_character C hρ hρχ hσχ,
    finrank_sq_eq_center_index C hρ hρχ⟩

end Langlands.RealCoveringGroups
