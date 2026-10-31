import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GenuineCharacter
import Mathlib.RepresentationTheory.Character
import Mathlib.GroupTheory.Index

/-!
# Genuine irreducible representations with a prescribed central character

For a finite double cover of an abelian group, two genuine irreducible complex
representations with the same central character are isomorphic. The square of the
dimension of either representation is the index of the center.

## Knowledge base

The home node is `unitary_shimura.genuine_central_character_uniqueness`, in the topic
`RepresentationTheory.RealCoveringGroups`. These results assume the representations
are given; existence and the decomposition of an induced representation are separate results.
-/

namespace Langlands.RealCoveringGroups

open scoped MonoidAlgebra

variable {G E V W : Type*} [CommGroup G] [Group E]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
variable (C : RealCoveringGroup.AlgebraicDoubleCover G E)
variable {ρ : Representation ℂ E V} {σ : Representation ℂ E W}
variable {χ : Subgroup.center E →* ℂˣ}

/-- On the center, the character is the dimension times the central character. -/
theorem character_eq_finrank_mul (hχ : HasCentralCharacter ρ χ) (z : Subgroup.center E) :
    ρ.character (z : E) = (Module.finrank ℂ V : ℂ) * (χ z : ℂ) := by
  have hz : ρ (z : E) = (χ z : ℂ) • LinearMap.id := by
    ext v
    exact hχ z v
  simp [Representation.character, hz, mul_comm]

private theorem finrank_ne_zero_of_irreducible [Representation.IsIrreducible ρ] :
    Module.finrank ℂ V ≠ 0 := by
  have : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[E] ρ.asModule
  have : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  exact ne_of_gt Module.finrank_pos

section Finite

variable [Fintype E]

/-- The sum of the products of two genuine characters with the same central character
is supported on the center. -/
theorem sum_character_mul_character_inv (hρ : C.IsGenuine ρ)
    (hρχ : HasCentralCharacter ρ χ) (hσχ : HasCentralCharacter σ χ) :
    (∑ g : E, ρ.character g * σ.character g⁻¹) =
      (Nat.card (Subgroup.center E) : ℂ) * Module.finrank ℂ V * Module.finrank ℂ W := by
  classical
  have hz (z : Subgroup.center E) :
      ρ.character (z : E) * σ.character (z : E)⁻¹ =
        (Module.finrank ℂ V : ℂ) * Module.finrank ℂ W := by
    rw [character_eq_finrank_mul hρχ z,
      show (z : E)⁻¹ = ((z⁻¹ : Subgroup.center E) : E) from rfl,
      character_eq_finrank_mul hσχ z⁻¹]
    have hχz : (χ z : ℂ) * (χ z⁻¹ : ℂ) = 1 := by
      rw [← Units.val_mul, ← map_mul]
      simp
    calc
      (Module.finrank ℂ V : ℂ) * (χ z : ℂ) *
          (Module.finrank ℂ W * (χ z⁻¹ : ℂ)) =
          (Module.finrank ℂ V : ℂ) * Module.finrank ℂ W *
            ((χ z : ℂ) * (χ z⁻¹ : ℂ)) := by ring
      _ = (Module.finrank ℂ V : ℂ) * Module.finrank ℂ W := by rw [hχz, mul_one]
  calc
    (∑ g : E, ρ.character g * σ.character g⁻¹) =
        ∑ _z : Subgroup.center E, (Module.finrank ℂ V : ℂ) * Module.finrank ℂ W := by
      have hs := Finset.sum_congr_set (Subgroup.center E : Set E)
        (fun g ↦ ρ.character g * σ.character g⁻¹)
        (fun _ ↦ (Module.finrank ℂ V : ℂ) * Module.finrank ℂ W)
        (fun g hg ↦ hz ⟨g, hg⟩)
        (fun g hg ↦ by rw [character_eq_zero_of_not_mem_center C ρ hρ hg, zero_mul])
      have he : (Subgroup.center E : Set E) ≃ Subgroup.center E :=
        { toFun := fun z ↦ ⟨z.val, z.property⟩
          invFun := fun z ↦ ⟨z.val, z.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
        Nat.card_congr he] using hs
    _ = (Nat.card (Subgroup.center E) : ℂ) * Module.finrank ℂ V * Module.finrank ℂ W := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_eq_nat_card, mul_assoc]

/-- Two genuine irreducible complex representations of a finite double cover of an
abelian group with the same central character are isomorphic.
-/
theorem nonempty_equiv_of_genuine_central_character
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ]
    (hρ : C.IsGenuine ρ) (hρχ : HasCentralCharacter ρ χ)
    (hσχ : HasCentralCharacter σ χ) : Nonempty (Representation.Equiv ρ σ) := by
  classical
  have : Invertible (Nat.card E : ℂ) := invertibleOfNonzero (NeZero.ne (Nat.card E : ℂ))
  have h := Representation.char_orthonormal ρ σ
  rw [sum_character_mul_character_inv C hρ hρχ hσχ] at h
  have hV : (Module.finrank ℂ V : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (finrank_ne_zero_of_irreducible (ρ := ρ))
  have hW : (Module.finrank ℂ W : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (finrank_ne_zero_of_irreducible (ρ := σ))
  have hz : (Nat.card (Subgroup.center E) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos.ne')
  have hE : (Nat.card E : ℂ) ≠ 0 := NeZero.ne _
  have hne : (Nat.card E : ℂ)⁻¹ *
      ((Nat.card (Subgroup.center E) : ℂ) * Module.finrank ℂ V * Module.finrank ℂ W) ≠ 0 :=
    mul_ne_zero (inv_ne_zero hE) (mul_ne_zero (mul_ne_zero hz hV) hW)
  by_cases he : Nonempty (Representation.Equiv σ ρ)
  · exact ⟨he.some.symm⟩
  · simp only [if_neg he] at h
    exact (hne h).elim

/-- The square of the dimension of a genuine irreducible complex representation of a
finite double cover of an abelian group is the index of the center.
-/
theorem finrank_sq_eq_center_index [Representation.IsIrreducible ρ]
    (hρ : C.IsGenuine ρ) (hρχ : HasCentralCharacter ρ χ) :
    Module.finrank ℂ V ^ 2 = (Subgroup.center E).index := by
  classical
  have : Invertible (Nat.card E : ℂ) := invertibleOfNonzero (NeZero.ne (Nat.card E : ℂ))
  have h := Representation.char_orthonormal ρ ρ
  rw [sum_character_mul_character_inv C hρ hρχ hρχ] at h
  have he : Nonempty (Representation.Equiv ρ ρ) := ⟨Representation.Equiv.refl ρ⟩
  simp only [if_pos he] at h
  have hE : (Nat.card E : ℂ) ≠ 0 := NeZero.ne _
  have hc : (Nat.card (Subgroup.center E) : ℂ) * (Module.finrank ℂ V : ℂ) ^ 2 =
      (Nat.card E : ℂ) := by
    have hm := congrArg (fun z : ℂ ↦ (Nat.card E : ℂ) * z) h
    simpa [← mul_assoc, hE, pow_two] using hm
  have hn : Nat.card (Subgroup.center E) * Module.finrank ℂ V ^ 2 = Nat.card E := by
    exact_mod_cast hc
  have hz : 0 < Nat.card (Subgroup.center E) := Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_left hz
  exact hn.trans (Subgroup.card_mul_index (Subgroup.center E)).symm

/-- Genuine irreducible representations of a finite double cover of an abelian group
are determined by their central character, and their squared dimension is the index
of the center.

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

end Finite

end Langlands.RealCoveringGroups
