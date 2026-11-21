import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GenuineCharacter
import Mathlib.RepresentationTheory.Character
import Mathlib.GroupTheory.Index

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

/-- If two representations have the same central character, the action on their
space of linear maps descends to the quotient by the center. -/
private def linHomQuotient (hρχ : HasCentralCharacter ρ χ)
    (hσχ : HasCentralCharacter σ χ) :
    Representation ℂ (E ⧸ Subgroup.center E) (V →ₗ[ℂ] W) := by
  letI : Representation.IsTrivial ((Representation.linHom ρ σ).comp
      (Subgroup.center E).subtype) :=
    ⟨fun z ↦ by
      ext f v
      change σ (z : E) (f (ρ ((z : E)⁻¹) v)) = f v
      rw [show (z : E)⁻¹ = ((z⁻¹ : Subgroup.center E) : E) from rfl,
        hρχ z⁻¹, map_smul, map_smul, hσχ z, smul_smul,
        ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, one_smul]⟩
  exact (Representation.linHom ρ σ).ofQuotient (Subgroup.center E)

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
private theorem invariants_linHomQuotient (hρχ : HasCentralCharacter ρ χ)
    (hσχ : HasCentralCharacter σ χ) :
    (linHomQuotient hρχ hσχ).invariants = (Representation.linHom ρ σ).invariants := by
  ext f
  simp only [Representation.mem_invariants]
  constructor
  · intro h g
    exact h (g : E ⧸ Subgroup.center E)
  · intro h q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact h g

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

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- With finite central quotient, averaging over the quotient turns a linear
retraction between representations with the same central character into an
equivariant retraction. -/
theorem exists_intertwiningMap_leftInverse_of_central_character
    [(Subgroup.center E).FiniteIndex]
    (hρχ : HasCentralCharacter ρ χ) (hσχ : HasCentralCharacter σ χ)
    (i : σ.IntertwiningMap ρ) (hi : Function.Injective i) :
    ∃ p : ρ.IntertwiningMap σ, Function.LeftInverse p i := by
  classical
  obtain ⟨p, hp⟩ := i.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  have hp' (x : W) : p (i x) = x := DFunLike.congr_fun hp x
  let Q := E ⧸ Subgroup.center E
  let : Fintype Q := Fintype.ofFinite Q
  let : Invertible (Fintype.card Q : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let τ := linHomQuotient hρχ hσχ
  have ha : τ.averageMap p ∈ (Representation.linHom ρ σ).invariants := by
    rw [← invariants_linHomQuotient hρχ hσχ]
    exact τ.averageMap_invariant p
  refine ⟨Representation.invariantsEquivIntertwiningMap ρ σ ⟨τ.averageMap p, ha⟩, ?_⟩
  intro x
  change (τ.averageMap p) (i x) = x
  have hq (q : Q) : (τ q p) (i x) = x := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    change σ g (p (ρ g⁻¹ (i x))) = x
    rw [← i.isIntertwining, hp']
    simp [← Module.End.mul_apply, ← map_mul]
  simp [Representation.averageMap, GroupAlgebra.average, map_sum, hq,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℂ V] in
/-- If the center has finite index, every complex representation with a central
character is completely reducible. -/
theorem HasCentralCharacter.isSemisimpleModule [(Subgroup.center E).FiniteIndex]
    (hρχ : HasCentralCharacter ρ χ) : IsSemisimpleModule ℂ[E] ρ.asModule := by
  refine (isSemisimpleModule_iff ℂ[E] ρ.asModule).mpr ⟨fun N ↦ ?_⟩
  let : Module ℂ (RestrictScalars ℂ ℂ[E] N) := RestrictScalars.module ℂ ℂ[E] N
  let τ := Representation.ofModule (k := ℂ) (G := E) N
  have hτχ : HasCentralCharacter τ χ := by
    intro z v
    apply Subtype.ext
    change (MonoidAlgebra.single (z : E) 1 • v.1 : ρ.asModule) =
      algebraMap ℂ ℂ[E] (χ z : ℂ) • v.1
    rw [Representation.single_smul, one_smul, IsScalarTower.algebraMap_smul]
    exact hρχ z v.1
  let c : τ.asModule ≃ₗ[ℂ[E]] N :=
    { toAddEquiv := τ.asModuleEquiv.toAddEquiv.trans (RestrictScalars.addEquiv ℂ ℂ[E] N)
      map_smul' := fun r x ↦ Representation.smul_ofModule_asModule N r x }
  let i : τ.IntertwiningMap ρ :=
    (Representation.IntertwiningMap.equivLinearMapAsModule τ ρ).symm
      (N.subtype.comp c.toLinearMap)
  have hi : Function.Injective i := N.subtype_injective.comp c.injective
  obtain ⟨p, hp⟩ := exists_intertwiningMap_leftInverse_of_central_character hρχ hτχ i hi
  let P : ρ.asModule →ₗ[ℂ[E]] N := c.toLinearMap.comp
    (Representation.IntertwiningMap.equivLinearMapAsModule ρ τ p)
  refine ⟨P.ker, LinearMap.isCompl_of_proj ?_⟩
  intro x
  have hx := congrArg c (hp (c.symm x))
  change P (N.subtype (c (c.symm x))) = c (c.symm x) at hx
  simpa only [c.apply_symm_apply, Submodule.subtype_apply] using hx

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

end Finite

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
