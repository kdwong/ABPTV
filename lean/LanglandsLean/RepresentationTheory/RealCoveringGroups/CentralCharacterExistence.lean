import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCentralCharacter
import Mathlib.RepresentationTheory.FiniteIndex
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.FDRep

/-!
# Existence of irreducible representations with a prescribed central character

If the center of a group has finite index, each complex character of the center
is the central character of an irreducible finite-dimensional complex representation.

## Knowledge base

The home node is `unitary_shimura.central_character_existence`, in the topic
`RepresentationTheory.RealCoveringGroups`.
-/

namespace Langlands.RealCoveringGroups

open scoped MonoidAlgebra

variable {E : Type*} [Group E]

/-- Every irreducible finite-dimensional complex representation has a central character. -/
theorem exists_has_central_character_of_irreducible
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ E V) [Representation.IsIrreducible ρ] :
    ∃ χ : Subgroup.center E →* ℂˣ, HasCentralCharacter ρ χ := by
  let e : ℂ ≃ₐ[ℂ] ρ.IntertwiningMap ρ :=
    AlgEquiv.ofBijective (Algebra.ofId ℂ (ρ.IntertwiningMap ρ))
      Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
  let c : Subgroup.center E →* ρ.IntertwiningMap ρ :=
    { toFun := fun z ↦ Representation.IntertwiningMap.centralMul ρ z z.property
      map_one' := by
        apply Representation.IntertwiningMap.ext
        exact ρ.map_one
      map_mul' := fun z w ↦ by
        apply Representation.IntertwiningMap.ext
        exact ρ.map_mul z w }
  let χ : Subgroup.center E →* ℂˣ :=
    (Units.map e.symm.toMonoidHom).comp c.toHomUnits
  refine ⟨χ, fun z v ↦ ?_⟩
  have hz : e (χ z : ℂ) = c z := e.apply_symm_apply (c z)
  exact (congrArg (fun f : ρ.IntertwiningMap ρ ↦ f v) hz).symm

/-- A nonzero complex representation has at most one central character. -/
theorem HasCentralCharacter.eq {V : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    {ρ : Representation ℂ E V} {χ ψ : Subgroup.center E →* ℂˣ}
    (hχ : HasCentralCharacter ρ χ) (hψ : HasCentralCharacter ρ ψ) : χ = ψ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  apply MonoidHom.ext
  intro z
  apply Units.ext
  exact smul_left_injective ℂ hv ((hχ z v).symm.trans (hψ z v))

/-- Coinduction from a character of the center has that central character. -/
theorem has_central_character_coind (χ : Subgroup.center E →* ℂˣ) :
    HasCentralCharacter
      (Representation.coind (Subgroup.center E).subtype (centralCharacterRepresentation χ)) χ := by
  intro z f
  apply Subtype.ext
  funext x
  change f.1 (x * (z : E)) = (χ z : ℂ) • f.1 x
  rw [← (z.property.comm x).eq]
  exact (f.2 z x).trans (centralCharacterRepresentation_apply χ z (f.1 x))

/-- Evaluation on representatives of the right cosets identifies coinduction
with the space of functions on those cosets, after choosing representatives. -/
noncomputable def coindEquivRightCosets
    {E A : Type*} [Group E] [AddCommGroup A] [Module ℂ A]
    (S : Subgroup E) (σ : Representation ℂ S A) :
    Representation.coindV S.subtype σ ≃ₗ[ℂ] (Quotient (QuotientGroup.rightRel S) → A) := by
  classical
  let := QuotientGroup.rightRel S
  let Q := Quotient (QuotientGroup.rightRel S)
  choose i hi using (Quotient.mk'_surjective (α := E))
  let γ (g : E) : S := ⟨g * (i (Quotient.mk' g))⁻¹,
    QuotientGroup.rightRel_apply.1 (Quotient.eq'.1 (hi (Quotient.mk' g)))⟩
  have hmk (s : S) (g : E) : Quotient.mk' (s.1 * g) = Quotient.mk' g :=
    Quotient.eq'.2 (QuotientGroup.rightRel_apply.2 (by simp))
  have hγ (s : S) (g : E) : γ (s.1 * g) = s * γ g := by
    ext
    simp [mul_assoc, γ, hmk]
  let f : Representation.coindV S.subtype σ →ₗ[ℂ] (Q → A) :=
    LinearMap.pi fun q ↦ (LinearMap.proj (i q)).comp (Submodule.subtype _)
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      apply Subtype.ext
      funext g
      have h := congrFun hab (Quotient.mk' g)
      change a.1 (i (Quotient.mk' g)) = b.1 (i (Quotient.mk' g)) at h
      have ha := a.2 (γ g) (i (Quotient.mk' g))
      have hb := b.2 (γ g) (i (Quotient.mk' g))
      simpa only [Subgroup.subtype_apply, γ, mul_assoc, inv_mul_cancel, mul_one] using
        ha.trans ((congrArg (σ (γ g)) h).trans hb.symm)
    · intro y
      let x (g : E) : A := σ (γ g) (y (Quotient.mk' g))
      have hx : x ∈ Representation.coindV S.subtype σ := by
        intro s g
        simp [x, ← Module.End.mul_apply, ← map_mul, hmk, hγ]
      refine ⟨⟨x, hx⟩, ?_⟩
      funext q
      change σ (γ (i q)) (y (Quotient.mk' (i q))) = y q
      have hγi : γ (i q) = 1 := by
        ext
        simp [γ, hi]
      rw [hi, hγi, map_one]
      rfl
  exact LinearEquiv.ofBijective f hf

/-- Coinduction from a finite-index subgroup preserves finite dimension. -/
theorem finiteDimensional_coind_of_finiteIndex
    {E A : Type*} [Group E] [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    (S : Subgroup E) [S.FiniteIndex] (σ : Representation ℂ S A) :
    FiniteDimensional ℂ (Representation.coindV S.subtype σ) := by
  let : Fintype (E ⧸ S) := Subgroup.fintypeQuotientOfFiniteIndex
  let : Fintype (Quotient (QuotientGroup.rightRel S)) := Fintype.ofEquiv _
    (QuotientGroup.quotientRightRelEquivQuotientLeftRel S).symm
  exact Module.Finite.equiv (coindEquivRightCosets S σ).symm

set_option backward.isDefEq.respectTransparency false in
/-- Every complex character of the center, when the center has finite index,
is the central character of an irreducible finite-dimensional complex representation.

Blueprint: unitary_shimura.central_character_existence
-/
theorem exists_irreducible_has_central_character [(Subgroup.center E).FiniteIndex]
    (χ : Subgroup.center E →* ℂˣ) :
    ∃ W : FDRep ℂ E, Representation.IsIrreducible W.ρ ∧ HasCentralCharacter W.ρ χ := by
  classical
  let χρ := centralCharacterRepresentation χ
  let A : Rep ℂ (Subgroup.center E) := Rep.of χρ
  let V := Representation.coindV (Subgroup.center E).subtype χρ
  let ρ : Representation ℂ E V := Representation.coind (Subgroup.center E).subtype χρ
  have hcentral : HasCentralCharacter ρ χ := has_central_character_coind χ
  have : FiniteDimensional ℂ V :=
    finiteDimensional_coind_of_finiteIndex (Subgroup.center E) χρ
  have : IsSemisimpleModule ℂ[E] ρ.asModule := hcentral.isSemisimpleModule
  let f : V := ⟨Rep.indToCoindAux A 1 1, fun z x ↦
    Rep.indToCoindAux_mul_snd 1 x 1 z⟩
  have hf : f ≠ 0 := by
    intro h
    have h1 := congrArg (fun v : V ↦ v.1 1) h
    simp [f] at h1
  have : Nontrivial V := ⟨⟨f, 0, hf⟩⟩
  let : AddCommGroup ρ.asModule := inferInstanceAs (AddCommGroup V)
  have : Nontrivial ρ.asModule := ρ.asModuleEquiv.nontrivial
  obtain ⟨N, hN⟩ := IsSemisimpleModule.exists_simple_submodule ℂ[E] ρ.asModule
  let σ := Representation.ofModule (k := ℂ) (G := E) N
  have hσ : Representation.IsIrreducible σ :=
    (Representation.isSimpleModule_iff_irreducible_ofModule N).mp hN
  have hσχ : HasCentralCharacter σ χ := by
    intro z v
    apply Subtype.ext
    change (MonoidAlgebra.single (z : E) 1 • v.1 : ρ.asModule) =
      algebraMap ℂ ℂ[E] (χ z : ℂ) • v.1
    rw [Representation.single_smul, one_smul, IsScalarTower.algebraMap_smul]
    change ρ (z : E) v.1 = (χ z : ℂ) • v.1
    exact hcentral z v.1
  let eN : RestrictScalars ℂ ℂ[E] N ≃ₗ[ℂ] N :=
    { toAddEquiv := RestrictScalars.addEquiv ℂ ℂ[E] N
      map_smul' := fun r x ↦ by
        change algebraMap ℂ ℂ[E] r • (RestrictScalars.addEquiv ℂ ℂ[E] N x) =
          r • RestrictScalars.addEquiv ℂ ℂ[E] N x
        exact IsScalarTower.algebraMap_smul ℂ[E] r _ }
  have : Module.Finite ℂ N :=
    FiniteDimensional.of_injective (N.subtype.restrictScalars ℂ) Subtype.val_injective
  have : Module.Finite ℂ (RestrictScalars ℂ ℂ[E] N) := Module.Finite.equiv eN.symm
  let e := (Module.finBasis ℂ (RestrictScalars ℂ ℂ[E] N)).equivFun
  let τ : Representation ℂ E (Fin (Module.finrank ℂ (RestrictScalars ℂ ℂ[E] N)) → ℂ) :=
    e.conjRingEquiv.toMonoidHom.comp σ
  let f : σ.IntertwiningMap τ := ⟨e.toLinearMap, fun g ↦ by ext v; simp [τ]⟩
  let fR := Representation.IntertwiningMap.equivLinearMapAsModule σ τ f
  have hfR : Function.Bijective fR := e.bijective
  have hτ : Representation.IsIrreducible τ := by
    rw [Representation.irreducible_iff_isSimpleModule_asModule]
    exact (LinearMap.isSimpleModule_iff_of_bijective fR hfR).mp
      ((Representation.irreducible_iff_isSimpleModule_asModule σ).mp hσ)
  refine ⟨FDRep.of τ, hτ, ?_⟩
  intro z v
  change e (σ (z : E) (e.symm v)) = (χ z : ℂ) • v
  rw [hσχ z, e.map_smul, e.apply_symm_apply]

end Langlands.RealCoveringGroups
