import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralCharacterExistence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCentralCharacter
import Mathlib.RepresentationTheory.FiniteIndex
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.SimpleModule.Isotypic

/-!
# Induction from a genuine central character

For a finite double cover of an abelian group, the representation induced from a
genuine central character is a direct sum of copies of its unique irreducible
representation. The multiplicity equals the dimension of that representation.

## Knowledge base

The home node is `unitary_shimura.induced_central_character`, in the topic
`RepresentationTheory.RealCoveringGroups`.
-/

namespace Langlands.RealCoveringGroups

open scoped MonoidAlgebra DirectSum

private theorem finrank_coind_eq_index_mul
    {E A : Type*} [Group E] [Finite E] [AddCommGroup A] [Module ℂ A]
    [FiniteDimensional ℂ A] (S : Subgroup E) (σ : Representation ℂ S A) :
    Module.finrank ℂ (Representation.coindV S.subtype σ) =
      S.index * Module.finrank ℂ A := by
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
  let e := LinearEquiv.ofBijective f hf
  let : Fintype Q := Fintype.ofFinite Q
  calc
    Module.finrank ℂ (Representation.coindV S.subtype σ) =
        Module.finrank ℂ (Q → A) := e.finrank_eq
    _ = Nat.card Q * Module.finrank ℂ A := by
      rw [Module.finrank_pi_fintype]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_eq_nat_card, Nat.cast_id]
    _ = S.index * Module.finrank ℂ A := by
      rw [show Nat.card Q = S.index from
        Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel S)]

private theorem exists_equiv_directSum_of_isIsotypic
    {E V W : Type*} [Group E] [Finite E]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ E V) (ρ : Representation ℂ E W)
    (h : IsIsotypicOfType ℂ[E] τ.asModule ρ.asModule) :
    ∃ n : ℕ, Nonempty (Representation.Equiv τ
      (Representation.directSum (fun _ : Fin n ↦ ρ))) := by
  classical
  have : Module.Finite ℂ[E] τ.asModule :=
    Module.Finite.of_restrictScalars_finite ℂ ℂ[E] τ.asModule
  obtain ⟨n, ⟨e⟩⟩ := h.linearEquiv_fun
  let l : V ≃ₗ[ℂ] (⨁ _ : Fin n, W) :=
    τ.asModuleEquiv.symm.trans ((e.restrictScalars ℂ).trans
      ((LinearEquiv.piCongrRight fun _ : Fin n ↦ ρ.asModuleEquiv).trans
        (DirectSum.linearEquivFunOnFintype ℂ (Fin n) (fun _ ↦ W)).symm))
  refine ⟨n, ⟨Representation.Equiv.mk l ?_⟩⟩
  intro g
  ext v j
  change ρ.asModuleEquiv (e (τ.asModuleEquiv.symm (τ g v)) j) =
    ρ g (ρ.asModuleEquiv (e (τ.asModuleEquiv.symm v) j))
  rw [τ.asModuleEquiv_symm_map_rho, e.map_smul]
  change ρ.asModuleEquiv (MonoidAlgebra.of ℂ E g • e (τ.asModuleEquiv.symm v) j) = _
  simp only [MonoidAlgebra.of_apply, Representation.single_smul, one_smul]
  rfl

private theorem isIsotypic_of_equiv_ofModule
    {E V W : Type*} [Group E]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ E V) (ρ : Representation ℂ E W)
    (h : ∀ (N : Submodule ℂ[E] τ.asModule), IsSimpleModule ℂ[E] N →
      Nonempty (Representation.Equiv (Representation.ofModule (k := ℂ) (G := E) N) ρ)) :
    IsIsotypicOfType ℂ[E] τ.asModule ρ.asModule := by
  intro N hN
  obtain ⟨e⟩ := h N hN
  let σ := Representation.ofModule (k := ℂ) (G := E) N
  let f := Representation.IntertwiningMap.equivLinearMapAsModule σ ρ e.toIntertwiningMap
  let e' : σ.asModule ≃ₗ[ℂ[E]] ρ.asModule := LinearEquiv.ofBijective f e.bijective
  let c : σ.asModule ≃ₗ[ℂ[E]] N :=
    { toAddEquiv := σ.asModuleEquiv.toAddEquiv.trans (RestrictScalars.addEquiv ℂ ℂ[E] N)
      map_smul' := fun r x ↦ Representation.smul_ofModule_asModule N r x }
  exact ⟨c.symm.trans e'⟩

set_option backward.isDefEq.respectTransparency false in
/-- The representation induced from a genuine central character is a direct sum of
copies of its irreducible representation, with multiplicity equal to its dimension.

Blueprint: unitary_shimura.induced_central_character
-/
theorem nonempty_equiv_ind_central_character
    {G E V : Type*} [CommGroup G] [Group E] [Fintype E]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (ρ : Representation ℂ E V)
    [Representation.IsIrreducible ρ] {χ : Subgroup.center E →* ℂˣ}
    (hρ : C.IsGenuine ρ) (hχ : HasCentralCharacter ρ χ) :
    Nonempty (Representation.Equiv
      (Rep.ind (Subgroup.center E).subtype (Rep.of (centralCharacterRepresentation χ))).ρ
      (Representation.directSum (fun _ : Fin (Module.finrank ℂ V) ↦ ρ))) := by
  classical
  let A := Rep.of (centralCharacterRepresentation χ)
  let U := Representation.coindV (Subgroup.center E).subtype (centralCharacterRepresentation χ)
  let τ : Representation ℂ E U :=
    Representation.coind (Subgroup.center E).subtype (centralCharacterRepresentation χ)
  let : AddCommGroup τ.asModule := inferInstanceAs (AddCommGroup U)
  have hτχ : HasCentralCharacter τ χ := has_central_character_coind χ
  have hisotypic : IsIsotypicOfType ℂ[E] τ.asModule ρ.asModule := by
    apply isIsotypic_of_equiv_ofModule τ ρ
    intro N hN
    let σ := Representation.ofModule (k := ℂ) (G := E) N
    have : FiniteDimensional ℂ N :=
      FiniteDimensional.of_injective (N.subtype.restrictScalars ℂ) Subtype.val_injective
    let eN : RestrictScalars ℂ ℂ[E] N ≃ₗ[ℂ] N :=
      { toAddEquiv := RestrictScalars.addEquiv ℂ ℂ[E] N
        map_smul' := fun r x ↦ by
          change algebraMap ℂ ℂ[E] r • (RestrictScalars.addEquiv ℂ ℂ[E] N x) =
            r • RestrictScalars.addEquiv ℂ ℂ[E] N x
          exact IsScalarTower.algebraMap_smul ℂ[E] r _ }
    have : FiniteDimensional ℂ (RestrictScalars ℂ ℂ[E] N) := Module.Finite.equiv eN.symm
    have : Representation.IsIrreducible σ :=
      (Representation.isSimpleModule_iff_irreducible_ofModule N).mp hN
    have hσχ : HasCentralCharacter σ χ := by
      intro z v
      apply Subtype.ext
      change (MonoidAlgebra.single (z : E) 1 • v.1 : τ.asModule) =
        algebraMap ℂ ℂ[E] (χ z : ℂ) • v.1
      rw [Representation.single_smul, one_smul, IsScalarTower.algebraMap_smul]
      exact hτχ z v.1
    obtain ⟨e⟩ := nonempty_equiv_of_genuine_central_character C hρ hχ hσχ
    exact ⟨e.symm⟩
  obtain ⟨n, ⟨e⟩⟩ := exists_equiv_directSum_of_isIsotypic τ ρ hisotypic
  have hU : Module.finrank ℂ U = (Subgroup.center E).index := by
    simpa only [Module.finrank_self, mul_one] using
      finrank_coind_eq_index_mul (Subgroup.center E) (centralCharacterRepresentation χ)
  have hnd : n * Module.finrank ℂ V = (Subgroup.center E).index := by
    have h := e.toLinearEquiv.finrank_eq
    rw [Module.finrank_directSum] at h
    simpa only [hU, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id] using h.symm
  have hd : 0 < Module.finrank ℂ V := by
    have : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[E] ρ.asModule
    have : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
    exact Module.finrank_pos
  have hn : n = Module.finrank ℂ V := by
    apply Nat.eq_of_mul_eq_mul_left hd
    calc
      Module.finrank ℂ V * n = n * Module.finrank ℂ V := mul_comm _ _
      _ = (Subgroup.center E).index := hnd
      _ = Module.finrank ℂ V * Module.finrank ℂ V := by
        simpa only [pow_two] using (finrank_sq_eq_center_index C hρ hχ).symm
  subst n
  exact ⟨(Representation.equivOfIso (Rep.indCoindIso A)).trans e⟩

end Langlands.RealCoveringGroups
