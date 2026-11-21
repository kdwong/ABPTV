import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedSubquotientOrbit
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedSubquotientEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.JointActionEquivalence

/-! # Joint equivalences of principal series and their distinguished subquotients -/

noncomputable section

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- A joint equivalence of ambient representations carries their simple
subquotients containing the specified compact type to isomorphic
joint representations.

Blueprint: unitary_shimura.pseudospherical_compact_type_coefficients
-/
theorem jointCompactTypeSubquotientsEquivalent_of_intertwining_equiv
    {K g U V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (μ : Representation ℂ K U)
    (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (π : Representation ℂ K W) (τ : g →ₗ⁅ℂ⁆ Module.End ℂ W)
    (eV : Representation.Equiv ρ π) (heV : ∀ X v, eV (σ X v) = τ X (eV v))
    (hD : HasDistinguishedJointTypeSubquotient μ ρ σ) :
    JointCompactTypeSubquotientsEquivalent μ ρ σ π τ := by
  classical
  unfold JointCompactTypeSubquotientsEquivalent
  intro A B κ κ' P N S T hP hS fP fS hfP hfS
  let : AddCommGroup P := Submodule.addCommGroup (R := A) (M := V) P
  let : AddCommGroup S := Submodule.addCommGroup (R := B) (M := W) S
  obtain ⟨E, hE⟩ := exists_jointActionAlgebra_equiv_of_intertwining_equiv ρ σ π τ eV heV
  let : Module A B := E.toAlgHom.toModule
  let : Module A W := Module.compHom W E.toRingHom
  let : IsScalarTower A B W := ⟨fun a b w ↦ mul_smul (E a) b w⟩
  let : IsScalarTower ℂ A W := ⟨fun c a w ↦ by
    change E (c • a) • w = c • (E a • w)
    rw [map_smul]
    exact smul_assoc c (E a) w⟩
  let : Module A S := Submodule.module' S
  let : IsScalarTower A B S := Submodule.isScalarTower S
  let : Module A (S ⧸ T) := Module.compHom (S ⧸ T) E.toRingHom
  let : IsScalarTower A B (S ⧸ T) := ⟨fun a b v ↦ mul_smul (E a) b v⟩
  let : IsScalarTower ℂ A (S ⧸ T) := ⟨fun c a v ↦ by
    change E (c • a) • v = c • (E a • v)
    rw [map_smul]
    exact smul_assoc c (E a) v⟩
  have hκ (k : K) : E (κ k) = κ' k := by
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := eV.surjective w
    exact (hE (κ k) v).symm.trans (eV.toIntertwiningMap.isIntertwining ρ π k v)
  have hσ (X : g) : E (jointActionLieHom ρ σ X) = jointActionLieHom π τ X := by
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := eV.surjective w
    exact (hE (jointActionLieHom ρ σ X) v).symm.trans (heV X v)
  let eA : V ≃ₗ[A] W :=
    { eV.toLinearEquiv.toEquiv with
      map_add' := fun v w ↦ eV.map_add v w
      map_smul' := fun a v ↦ hE a v }
  have hsmul (a : A) (v : S ⧸ T) : (a • v : S ⧸ T) = E a • v := by
    rfl
  let : RingHomSurjective E.toRingHom := ⟨E.surjective⟩
  let idQ : (S ⧸ T) →ₛₗ[E.toRingHom] (S ⧸ T) :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := hsmul }
  have hQ : IsSimpleModule A (S ⧸ T) :=
    (LinearMap.isSimpleModule_iff_of_bijective idQ Function.bijective_id).mpr hS
  let fS' : μ.IntertwiningMap (algebraActionRepresentation κ (S ⧸ T)) :=
    ⟨fS.toLinearMap, fun k ↦ by
      apply LinearMap.ext
      intro u
      have h := fS.isIntertwining μ (algebraActionRepresentation κ' (S ⧸ T)) k u
      change fS (μ k u) = κ' k • fS u at h
      change fS (μ k u) = κ k • fS u
      rw [hsmul, hκ]
      exact h⟩
  have hfS' : fS' ≠ 0 := by
    intro h
    apply hfS
    apply DFunLike.ext
    intro u
    exact DFunLike.congr_fun h u
  let j : S →ₗ[A] V := eA.symm.toLinearMap.comp (S.subtype.restrictScalars A)
  obtain ⟨eR⟩ := nonempty_linearEquiv_of_distinguished_type_subquotient κ μ hD P N hP fP hfP
    j (eA.symm.injective.comp Subtype.val_injective)
    (T.mkQ.restrictScalars A) T.mkQ_surjective hQ fS' hfS'
  let e : Representation.Equiv (algebraActionRepresentation κ (P ⧸ N))
      (algebraActionRepresentation κ' (S ⧸ T)) :=
    .mk (eR.symm.restrictScalars ℂ) (fun k ↦ by
      apply LinearMap.ext
      intro v
      change eR.symm (κ k • v) = κ' k • eR.symm v
      rw [eR.symm.map_smul, hsmul, hκ])
  refine ⟨e, fun X v ↦ ?_⟩
  change eR.symm (jointActionLieHom ρ σ X • v) = jointActionLieHom π τ X • eR.symm v
  rw [eR.symm.map_smul, hsmul, hσ]

/-- A comparison between distinguished subquotients is invariant under
joint equivalences of the ambient representations at the two parameters.

Blueprint: unitary_shimura.pseudospherical_compact_type_coefficients
-/
theorem JointCompactTypeSubquotientsEquivalent.of_intertwining_equivs
    {K g U V₁ V₂ W₁ W₂ : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup W₁] [Module ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂]
    {μ : Representation ℂ K U}
    {ρ₁ : Representation ℂ K V₁} {d₁ : g →ₗ⁅ℂ⁆ Module.End ℂ V₁}
    {ρ₂ : Representation ℂ K V₂} {d₂ : g →ₗ⁅ℂ⁆ Module.End ℂ V₂}
    {π₁ : Representation ℂ K W₁} {s₁ : g →ₗ⁅ℂ⁆ Module.End ℂ W₁}
    {π₂ : Representation ℂ K W₂} {s₂ : g →ₗ⁅ℂ⁆ Module.End ℂ W₂}
    (h : JointCompactTypeSubquotientsEquivalent μ ρ₁ d₁ ρ₂ d₂)
    (h₁ : HasDistinguishedJointTypeSubquotient μ ρ₁ d₁)
    (h₂ : HasDistinguishedJointTypeSubquotient μ ρ₂ d₂)
    (e₁ : Representation.Equiv ρ₁ π₁) (he₁ : ∀ X v, e₁ (d₁ X v) = s₁ X (e₁ v))
    (e₂ : Representation.Equiv ρ₂ π₂) (he₂ : ∀ X v, e₂ (d₂ X v) = s₂ X (e₂ v)) :
    JointCompactTypeSubquotientsEquivalent μ π₁ s₁ π₂ s₂ :=
  ((jointCompactTypeSubquotientsEquivalent_of_intertwining_equiv μ ρ₁ d₁ π₁ s₁ e₁ he₁ h₁).symm.trans
    h h₁).trans
      (jointCompactTypeSubquotientsEquivalent_of_intertwining_equiv μ ρ₂ d₂ π₂ s₂ e₂ he₂ h₂) h₂

end Langlands.RealCoveringGroups
