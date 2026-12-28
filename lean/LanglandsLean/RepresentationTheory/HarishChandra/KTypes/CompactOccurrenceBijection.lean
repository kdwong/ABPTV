import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RationalRestriction
import Mathlib.RepresentationTheory.FDRep

/-! # Bijection on classes defined by occurrence of compact types -/

noncomputable section

open CategoryTheory

namespace Langlands.RealCoveringGroups

universe u

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]

/-- The compact type occurs if its space of compact intertwiners is nonzero.

Blueprint: harish_chandra.compact_multiplicities, unitary_shimura.distinguished_factor
-/
def JointRepresentation.ContainsCompactType
    (X : JointRepresentation.{u} K g) (a : FDRep ℂ K) : Prop :=
  ∃ f : Representation.IntertwiningMap a.ρ X.compactAction, f ≠ 0

set_option backward.isDefEq.respectTransparency false in
/-- Compact-type occurrence is invariant under isomorphism of the compact type.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem compact_occurrence_of_FDRep_iso
    {X : JointRepresentation.{u} K g} {a b : FDRep ℂ K}
    (e : a ≅ b) (h : X.ContainsCompactType a) : X.ContainsCompactType b := by
  obtain ⟨f, hf⟩ := h
  let E := FDRep.isoToLinearEquiv e.symm
  let T : Representation.IntertwiningMap b.ρ a.ρ :=
    ⟨E.toLinearMap, fun k ↦ by
      ext v
      change E (b.ρ k v) = a.ρ k (E v)
      rw [FDRep.Iso.conj_ρ e.symm k]
      simp [E]⟩
  refine ⟨f.comp T, fun hzero ↦ hf ?_⟩
  ext v
  obtain ⟨w, rfl⟩ := E.surjective v
  have hv := DFunLike.congr_fun hzero w
  exact hv

/-- A joint isomorphism intertwines the restricted actions as well. -/
theorem JointRepresentation.IsIsomorphic.restrictGroup
    {C : Type*} [Group C] {X Y : JointRepresentation.{u} K g}
    (h : X.IsIsomorphic Y) (ι : C →* K) :
    (X.restrictGroup ι).IsIsomorphic (Y.restrictGroup ι) := by
  obtain ⟨e, hk, hl⟩ := h
  exact ⟨e, fun c ↦ hk (ι c), hl⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- If occurrence matches the compact types and the joint representations
uniquely up to isomorphism in both directions, it defines their canonical
bijection on isomorphism classes.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_compactOccurrence_class_equiv
    {A : Type*} [Group A] (ι : K →* A)
    (Q : ObjectProperty (FDRep ℂ K)) (P : JointRepresentation.{u} A g → Prop)
    (hQ : ∀ a : Q.FullSubcategory, ∃ X : {X // P X}, (X.1.restrictGroup ι).ContainsCompactType a.obj)
    (hP : ∀ X : {X // P X}, ∃ a : Q.FullSubcategory, (X.1.restrictGroup ι).ContainsCompactType a.obj)
    (hXuniq : ∀ (a : Q.FullSubcategory) (X Y : {X // P X}),
      (X.1.restrictGroup ι).ContainsCompactType a.obj → (Y.1.restrictGroup ι).ContainsCompactType a.obj → X.1.IsIsomorphic Y.1)
    (hauniq : ∀ (a b : Q.FullSubcategory) (X : {X // P X}),
      (X.1.restrictGroup ι).ContainsCompactType a.obj → (X.1.restrictGroup ι).ContainsCompactType b.obj → Nonempty (a ≅ b)) :
    ∃ e : Quotient (isIsomorphicSetoid Q.FullSubcategory) ≃ JointRepresentation.IsomorphismClasses P,
      ∀ (a : Q.FullSubcategory) (X : {X // P X}),
        e (Quotient.mk _ a) = Quotient.mk _ X ↔ (X.1.restrictGroup ι).ContainsCompactType a.obj := by
  classical
  let R := JointRepresentation.isomorphismSetoid.comap
    (Subtype.val : {X // P X} → JointRepresentation.{u} A g)
  let F (a : Q.FullSubcategory) := (hQ a).choose
  have hF (a : Q.FullSubcategory) : ((F a).1.restrictGroup ι).ContainsCompactType a.obj := (hQ a).choose_spec
  let f : Quotient (isIsomorphicSetoid Q.FullSubcategory) → Quotient R :=
    Quotient.lift (fun a ↦ Quotient.mk R (F a)) fun a b ⟨i⟩ ↦
      Quotient.sound (hXuniq b (F a) (F b) (compact_occurrence_of_FDRep_iso (Q.ι.mapIso i) (hF a)) (hF b))
  have he (a : Q.FullSubcategory) (X : {X // P X}) :
      f (Quotient.mk _ a) = Quotient.mk R X ↔ (X.1.restrictGroup ι).ContainsCompactType a.obj := by
    constructor
    · intro h
      have heq : (F a).1.IsIsomorphic X.1 := Quotient.exact h
      obtain ⟨j, hj⟩ := hF a
      exact (heq.restrictGroup ι).exists_nonzero_intertwiner a.obj.ρ j hj
    · intro h
      exact Quotient.sound (hXuniq a (F a) X (hF a) h)
  have hinj : Function.Injective f := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b h
    have hh : ((F b).1.restrictGroup ι).ContainsCompactType a.obj := (he a (F b)).mp h
    exact Quotient.sound (hauniq a b (F b) hh (hF b))
  have hsurj : Function.Surjective f := by
    intro x
    refine Quotient.inductionOn x ?_
    intro X
    obtain ⟨a, ha⟩ := hP X
    exact ⟨Quotient.mk _ a, (he a X).mpr ha⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, he⟩

end Langlands.RealCoveringGroups
