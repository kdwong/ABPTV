import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraActionRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactOccurrenceBijection

/-!
# The central-character comparison in Proposition 5.6(4)

The inducing central-character bijection is the conclusion of corrected
Lemma 5.1(1). The scalar action on the compact extension follows by
restriction. The same scalar on the distinguished constituent follows
from the normalized principal-series central action.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

/-- Transport the central-character bijection of corrected Lemma 5.1(1)
through the compact and irreducible parametrizations. The resulting maps
evaluate as the central actions on the given representations.

Blueprint: unitary_shimura.pseudospherical_central_character_transfer
-/
theorem pseudospherical_central_character_bijections_of_inducing_bijection
    {G XM XK XJ : Type*} [Group G]
    (K M : Subgroup G) (hMK : M ≤ K) (hZ : Subgroup.center G ≤ M)
    (ε : Subgroup.center G)
    (V W : XM → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    (δ : ∀ x, Representation ℂ M (V x)) (μ : ∀ x, Representation ℂ K (V x))
    (J : ∀ x, Representation ℂ K (W x))
    (hμ : ∀ x, (μ x).comp (Subgroup.inclusion hMK) = δ x)
    (eM : XM ≃ {χ : Subgroup.center G →* ℂˣ | χ ε = -1})
    (hMχ : ∀ (x : XM) (z : Subgroup.center G) (v : V x),
      δ x (Subgroup.inclusion hZ z) v = ((eM x).1 z : ℂ) • v)
    (hJχ : ∀ (x : XM) (z : Subgroup.center G) (w : W x),
      J x (Subgroup.inclusion (hZ.trans hMK) z) w = ((eM x).1 z : ℂ) • w)
    (eK : XM ≃ XK) (eJ : XM ≃ XJ) :
    ∃ (eKZ : XK ≃ {χ : Subgroup.center G →* ℂˣ | χ ε = -1})
      (eJZ : XJ ≃ {χ : Subgroup.center G →* ℂˣ | χ ε = -1}),
      (∀ x, eKZ (eK x) = eM x ∧ eJZ (eJ x) = eM x) ∧
      ∀ (x : XM) (z : Subgroup.center G),
        (∀ v : V x, μ x (Subgroup.inclusion (hZ.trans hMK) z) v =
          ((eKZ (eK x)).1 z : ℂ) • v) ∧
        ∀ w : W x, J x (Subgroup.inclusion (hZ.trans hMK) z) w =
          ((eJZ (eJ x)).1 z : ℂ) • w := by
  let eKZ := eK.symm.trans eM
  let eJZ := eJ.symm.trans eM
  have hKZ (x : XM) : eKZ (eK x) = eM x := congrArg eM (eK.symm_apply_apply x)
  have hJZ (x : XM) : eJZ (eJ x) = eM x := congrArg eM (eJ.symm_apply_apply x)
  refine ⟨eKZ, eJZ, fun x ↦ ⟨hKZ x, hJZ x⟩, ?_⟩
  intro x z
  constructor
  · intro v
    rw [hKZ]
    exact (DFunLike.congr_fun
      (DFunLike.congr_fun (hμ x) (Subgroup.inclusion hZ z)) v).trans (hMχ x z v)
  · intro w
    rw [hJZ]
    exact hJχ x z w


open CategoryTheory in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The central-character bijections act by the stated scalar on every
compact or Harish-Chandra representative of the corresponding class.

Blueprint: unitary_shimura.pseudospherical_central_character_transfer
-/
theorem pseudospherical_centralCharacter_class_bijections
    {E g : Type*} [Group E] [LieRing g] [LieAlgebra ℂ g]
    (K M : Subgroup E) (hMK : M ≤ K) (hZ : Subgroup.center E ≤ M)
    (ε : Subgroup.center E)
    (Q : ObjectProperty (FDRep ℂ K)) (D : ObjectProperty (FDRep ℂ M))
    (JProp : JointRepresentation K g → Prop)
    (r : Quotient (isIsomorphicSetoid Q.FullSubcategory) ≃
      Quotient (isIsomorphicSetoid D.FullSubcategory))
    (e : Quotient (isIsomorphicSetoid Q.FullSubcategory) ≃ JointRepresentation.IsomorphismClasses JProp)
    (eM : Quotient (isIsomorphicSetoid D.FullSubcategory) ≃
      {χ : Subgroup.center E →* ℂˣ | χ ε = -1}) :
    let res := Action.res (FGModuleCat ℂ) (Subgroup.inclusion hMK)
    let F := r.symm.trans e
    (∀ a : Q.FullSubcategory, ∃ hd : D (res.obj a.obj),
      r (Quotient.mk _ a) = Quotient.mk _ ⟨res.obj a.obj, hd⟩) →
    (∀ (d : D.FullSubcategory) (z : Subgroup.center E) (v : d.obj),
      d.obj.ρ (Subgroup.inclusion hZ z) v = ((eM (Quotient.mk _ d)).1 z : ℂ) • v) →
    (∀ d : D.FullSubcategory, ∃ Y : {Y // JProp Y}, F (Quotient.mk _ d) = Quotient.mk _ Y ∧
      ∀ (z : Subgroup.center E) (v : Y.1.V),
        Y.1.compactAction (Subgroup.inclusion (hZ.trans hMK) z) v =
          ((eM (Quotient.mk _ d)).1 z : ℂ) • v) →
    ∃ (eKZ : Quotient (isIsomorphicSetoid Q.FullSubcategory) ≃ {χ : Subgroup.center E →* ℂˣ | χ ε = -1})
      (eJZ : JointRepresentation.IsomorphismClasses JProp ≃ {χ : Subgroup.center E →* ℂˣ | χ ε = -1}),
      (∀ x, eKZ (r.symm x) = eM x ∧ eJZ (F x) = eM x) ∧
      (∀ (a : Q.FullSubcategory) (z : Subgroup.center E) (v : a.obj),
        a.obj.ρ (Subgroup.inclusion (hZ.trans hMK) z) v = ((eKZ (Quotient.mk _ a)).1 z : ℂ) • v) ∧
      ∀ (X : {X // JProp X}) (z : Subgroup.center E) (v : X.1.V),
        X.1.compactAction (Subgroup.inclusion (hZ.trans hMK) z) v = ((eJZ (Quotient.mk _ X)).1 z : ℂ) • v := by
  intro res F hr hMχ hJχ
  let eKZ := r.trans eM
  let eJZ := F.symm.trans eM
  refine ⟨eKZ, eJZ, fun x ↦ ⟨congrArg eM (r.apply_symm_apply x), congrArg eM (F.symm_apply_apply x)⟩, ?_, ?_⟩
  · intro a z v
    obtain ⟨hd, ha⟩ := hr a
    let d : D.FullSubcategory := ⟨res.obj a.obj, hd⟩
    change a.obj.ρ (Subgroup.inclusion (hZ.trans hMK) z) v =
      ((eM (r (Quotient.mk _ a))).1 z : ℂ) • v
    rw [ha]
    exact hMχ d z v
  · intro X z v
    obtain ⟨d, hd⟩ := Quotient.exists_rep (F.symm (Quotient.mk _ X))
    have hX : F (Quotient.mk _ d) = Quotient.mk _ X :=
      (congrArg F hd).trans (F.apply_symm_apply _)
    obtain ⟨Y, hY, hYχ⟩ := hJχ d
    have hYX : Y.1.IsIsomorphic X.1 := Quotient.exact (hY.symm.trans hX)
    obtain ⟨i, hi, _⟩ := hYX
    obtain ⟨w, rfl⟩ := i.surjective v
    change X.1.compactAction (Subgroup.inclusion (hZ.trans hMK) z) (i w) =
      ((eM (F.symm (Quotient.mk _ X))).1 z : ℂ) • i w
    rw [← hd, ← hi, hYχ, map_smul]

end Langlands.RealCoveringGroups
