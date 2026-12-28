import LanglandsLean.RepresentationTheory.HarishChandra.CentralCharacters.GroupCentralCharacter
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Semisimple

/-! # Complete reducibility for a fixed central character and finite central quotient -/

namespace Langlands.RealCoveringGroups

open scoped MonoidAlgebra

variable {E V W : Type*} [Group E]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
variable {ρ : Representation ℂ E V} {σ : Representation ℂ E W}
variable {χ : Subgroup.center E →* ℂˣ}

/-- If two representations have the same central character, the action on their
space of linear maps descends to the quotient by the center. -/
def linHomQuotient (hρχ : HasCentralCharacter ρ χ)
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
theorem invariants_linHomQuotient (hρχ : HasCentralCharacter ρ χ)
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

end Langlands.RealCoveringGroups
