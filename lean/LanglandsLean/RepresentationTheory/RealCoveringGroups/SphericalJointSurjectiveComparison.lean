import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalTypeSemilinearEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.JointActionReparametrization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalSubquotientEquivalence

/-!
# The original spherical joint actions under a surjective comparison

The original generated action algebras are identified by conjugation through
the given ambient equivalence. Distinguished spherical existence and
uniqueness transfer algebraically, without a compact Lie structure above.
Every quotient comparison retains the original target action algebra.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K K' g h V W : Type*} [Group K] [Group K']
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
  (π : Representation ℂ K' W) (τ : h →ₗ⁅ℂ⁆ Module.End ℂ W)

local instance sphericalJointSourceAddCommGroup
    (P : Submodule (jointActionAlgebra ρ σ) V) : AddCommGroup P :=
  Submodule.addCommGroup (R := jointActionAlgebra ρ σ) P
local instance sphericalJointTargetAddCommGroup
    (P : Submodule (jointActionAlgebra π τ) W) : AddCommGroup P :=
  Submodule.addCommGroup (R := jointActionAlgebra π τ) P

local notation "A" => jointActionAlgebra ρ σ
local notation "B" => jointActionAlgebra π τ
local notation "κ" => jointActionCompactHom ρ σ
local notation "κ'" => jointActionCompactHom π τ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- Surjective changes of the compact group and complex Lie algebra preserve
the distinguished spherical property of the two original joint actions.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem hasDistinguishedJointTypeSubquotient_trivial_iff_of_surjective_intertwining_equiv
    (q : K →* K') (hq : Function.Surjective q)
    (t : g →ₗ⁅ℂ⁆ h) (ht : Function.Surjective t)
    (eV : Representation.Equiv ρ (π.comp q))
    (heV : ∀ X v, eV (σ X v) = τ (t X) (eV v)) :
    HasDistinguishedJointTypeSubquotient (Representation.trivial ℂ K ℂ) ρ σ ↔
      HasDistinguishedJointTypeSubquotient (Representation.trivial ℂ K' ℂ) π τ := by
  obtain ⟨E, hE⟩ := exists_jointActionAlgebra_equiv_of_surjective_intertwining_equiv
    ρ σ π τ q hq t ht eV heV
  let : RingHomInvPair E.toRingHom E.symm.toRingHom :=
    RingHomInvPair.of_ringEquiv E.toRingEquiv
  let : RingHomInvPair E.symm.toRingHom E.toRingHom :=
    RingHomInvPair.of_ringEquiv_symm E.toRingEquiv
  let eA : V ≃ₛₗ[E.toRingHom] W := {
    eV.toLinearEquiv.toEquiv with
    map_add' := eV.map_add
    map_smul' := fun a v ↦ hE a v }
  have hκ (k : K) : E (κ k) = κ' (q k) := by
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := eV.surjective w
    exact (hE (κ k) v).symm.trans
      (eV.toIntertwiningMap.isIntertwining ρ (π.comp q) k v)
  have hmodules := hasDistinguishedTypeSubquotient_trivial_iff_of_semilinearEquiv
    E eA κ ((κ').comp q) hκ
  have hgroups := hasDistinguishedTypeSubquotient_trivial_comp_iff_of_surjective
    (V := W) κ' q hq
  exact hmodules.trans hgroups.symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- Every pair of original spherical simple subquotients is compared using
the actual surjective generators and the original target quotient actions.
The distinguished spherical property is supplied algebraically.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_equiv_spherical_subquotients_of_surjective_comparison
    (q : K →* K') (hq : Function.Surjective q)
    (t : g →ₗ⁅ℂ⁆ h) (ht : Function.Surjective t)
    (eV : Representation.Equiv ρ (π.comp q))
    (heV : ∀ X v, eV (σ X v) = τ (t X) (eV v))
    (hD : HasDistinguishedJointTypeSubquotient (Representation.trivial ℂ K ℂ) ρ σ)
    (P : Submodule A V) (N : Submodule A P) (hP : IsSimpleModule A (P ⧸ N))
    (wP : Representation.invariants (algebraActionRepresentation κ (P ⧸ N))) (hwP : wP ≠ 0)
    (S : Submodule B W) (T : Submodule B S) (hS : IsSimpleModule B (S ⧸ T))
    (wS : Representation.invariants (algebraActionRepresentation κ' (S ⧸ T))) (hwS : wS ≠ 0) :
    ∃ e : Representation.Equiv (algebraActionRepresentation κ (P ⧸ N))
        ((algebraActionRepresentation κ' (S ⧸ T)).comp q),
      ∀ (X : g) (v : P ⧸ N), e (jointActionModuleLieHom ρ σ (P ⧸ N) X v) =
        jointActionModuleLieHom π τ (S ⧸ T) (t X) (e v) := by
  classical
  obtain ⟨E, hE⟩ := exists_jointActionAlgebra_equiv_of_surjective_intertwining_equiv
    ρ σ π τ q hq t ht eV heV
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
  have hκ (k : K) : E (κ k) = κ' (q k) := by
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := eV.surjective w
    exact (hE (κ k) v).symm.trans
      (eV.toIntertwiningMap.isIntertwining ρ (π.comp q) k v)
  have hσ (X : g) : E (jointActionLieHom ρ σ X) = jointActionLieHom π τ (t X) := by
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := eV.surjective w
    exact (hE (jointActionLieHom ρ σ X) v).symm.trans (heV X v)
  let eA : V ≃ₗ[A] W :=
    { eV.toLinearEquiv.toEquiv with
      map_add' := fun v w ↦ eV.map_add v w
      map_smul' := fun a v ↦ hE a v }
  have hsmul (a : A) (v : S ⧸ T) : a • v = E a • v := rfl
  let : RingHomSurjective E.toRingHom := ⟨E.surjective⟩
  let idQ : (S ⧸ T) →ₛₗ[E.toRingHom] (S ⧸ T) :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := hsmul }
  have hQ : IsSimpleModule A (S ⧸ T) :=
    (LinearMap.isSimpleModule_iff_of_bijective idQ Function.bijective_id).mpr hS
  let μ := Representation.trivial ℂ K ℂ
  let fP : μ.IntertwiningMap (algebraActionRepresentation κ (P ⧸ N)) :=
    ⟨(LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (wP : P ⧸ N), fun k ↦ by
      apply LinearMap.ext
      intro c
      change c • (wP : P ⧸ N) =
        algebraActionRepresentation κ (P ⧸ N) k (c • (wP : P ⧸ N))
      rw [map_smul, wP.property k]⟩
  have hfP : fP ≠ 0 := by
    intro hz
    apply hwP
    apply Subtype.ext
    change (wP : P ⧸ N) = 0
    have he := DFunLike.congr_fun hz (1 : ℂ)
    change (1 : ℂ) • (wP : P ⧸ N) = 0 at he
    simpa only [one_smul] using he
  let fS : μ.IntertwiningMap (algebraActionRepresentation κ (S ⧸ T)) :=
    ⟨(LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (wS : S ⧸ T), fun k ↦ by
      apply LinearMap.ext
      intro c
      change c • (wS : S ⧸ T) =
        algebraActionRepresentation κ (S ⧸ T) k (c • (wS : S ⧸ T))
      rw [map_smul]
      apply congrArg (c • ·)
      change (wS : S ⧸ T) = κ k • (wS : S ⧸ T)
      rw [hsmul, hκ]
      exact (wS.property (q k)).symm⟩
  have hfS : fS ≠ 0 := by
    intro hz
    apply hwS
    apply Subtype.ext
    change (wS : S ⧸ T) = 0
    have he := DFunLike.congr_fun hz (1 : ℂ)
    change (1 : ℂ) • (wS : S ⧸ T) = 0 at he
    simpa only [one_smul] using he
  let j : S →ₗ[A] V := eA.symm.toLinearMap.comp (S.subtype.restrictScalars A)
  obtain ⟨eR⟩ := nonempty_linearEquiv_of_distinguished_type_subquotient κ μ hD P N hP fP hfP
    j (eA.symm.injective.comp Subtype.val_injective)
    (T.mkQ.restrictScalars A) T.mkQ_surjective hQ fS hfS
  let e : Representation.Equiv (algebraActionRepresentation κ (P ⧸ N))
      ((algebraActionRepresentation κ' (S ⧸ T)).comp q) :=
    .mk (eR.symm.restrictScalars ℂ) (fun k ↦ by
      apply LinearMap.ext
      intro v
      change eR.symm (κ k • v) = κ' (q k) • eR.symm v
      rw [eR.symm.map_smul, hsmul, hκ])
  refine ⟨e, fun X v ↦ ?_⟩
  change eR.symm (jointActionLieHom ρ σ X • v) =
    jointActionLieHom π τ (t X) • eR.symm v
  rw [eR.symm.map_smul, hsmul, hσ]

end Langlands.RealCoveringGroups
