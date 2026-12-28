import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactOccurrenceBijection

/-! # The class bijections defined by distinguished constituents -/

noncomputable section

open CategoryTheory

namespace Langlands.RealCoveringGroups

universe u

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Restriction and occurrence give the class bijections when every Cartan
type has a distinguished constituent, unique for its compact type, in
which every occurring compact type has the prescribed Cartan restriction.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_distinguishedOccurrence_class_equiv
    {K M g : Type*} [Group K] [Group M] [LieRing g] [LieAlgebra ℂ g]
    {A : Type*} [Group A] (ι : K →* A)
    (Q : ObjectProperty (FDRep ℂ K)) (D : ObjectProperty (FDRep ℂ M))
    (P : JointRepresentation.{u} A g → Prop)
    (r : Quotient (isIsomorphicSetoid Q.FullSubcategory) ≃
      Quotient (isIsomorphicSetoid D.FullSubcategory))
    (hP : ∀ X : {X // P X}, ∃ a : Q.FullSubcategory, (X.1.restrictGroup ι).ContainsCompactType a.obj)
    (hJ : ∀ d : D.FullSubcategory, ∃ (a : Q.FullSubcategory) (J : {X // P X}),
      r (Quotient.mk _ a) = Quotient.mk _ d ∧ (J.1.restrictGroup ι).ContainsCompactType a.obj ∧
      (∀ X : {X // P X}, (X.1.restrictGroup ι).ContainsCompactType a.obj → J.1.IsIsomorphic X.1) ∧
      ∀ b : Q.FullSubcategory, (J.1.restrictGroup ι).ContainsCompactType b.obj →
        r (Quotient.mk _ b) = Quotient.mk _ d) :
    ∃ e : Quotient (isIsomorphicSetoid Q.FullSubcategory) ≃ JointRepresentation.IsomorphismClasses P,
      (∀ (a : Q.FullSubcategory) (X : {X // P X}),
        e (Quotient.mk _ a) = Quotient.mk _ X ↔ (X.1.restrictGroup ι).ContainsCompactType a.obj) ∧
      ∀ (d : D.FullSubcategory) (a : Q.FullSubcategory) (X : {X // P X}),
        r (Quotient.mk _ a) = Quotient.mk _ d →
        ((r.symm.trans e) (Quotient.mk _ d) = Quotient.mk _ X ↔ (X.1.restrictGroup ι).ContainsCompactType a.obj) := by
  classical
  have hEach (a : Q.FullSubcategory) : ∃ J : {X // P X},
      (J.1.restrictGroup ι).ContainsCompactType a.obj ∧
      (∀ X : {X // P X}, (X.1.restrictGroup ι).ContainsCompactType a.obj → J.1.IsIsomorphic X.1) ∧
      ∀ b : Q.FullSubcategory, (J.1.restrictGroup ι).ContainsCompactType b.obj → Nonempty (a ≅ b) := by
    obtain ⟨d, hd⟩ := Quotient.exists_rep (r (Quotient.mk _ a))
    obtain ⟨b, J, hb, hJb, huniq, hres⟩ := hJ d
    have he : Nonempty (b ≅ a) := Quotient.exact (r.injective (hb.trans hd))
    obtain ⟨i⟩ := he
    refine ⟨J, compact_occurrence_of_FDRep_iso (Q.ι.mapIso i) hJb, ?_, ?_⟩
    · intro X hXa
      exact huniq X (compact_occurrence_of_FDRep_iso (Q.ι.mapIso i.symm) hXa)
    · intro c hJc
      exact Quotient.exact (r.injective (hd.symm.trans (hres c hJc).symm))
  have hXuniq (a : Q.FullSubcategory) (X Y : {X // P X})
      (hXa : (X.1.restrictGroup ι).ContainsCompactType a.obj) (hYa : (Y.1.restrictGroup ι).ContainsCompactType a.obj) :
      X.1.IsIsomorphic Y.1 := by
    obtain ⟨J, _, huniq, _⟩ := hEach a
    let s := JointRepresentation.isomorphismSetoid (K := A) (g := g)
    exact s.trans (s.symm (huniq X hXa)) (huniq Y hYa)
  have hauniq (a b : Q.FullSubcategory) (X : {X // P X})
      (hXa : (X.1.restrictGroup ι).ContainsCompactType a.obj) (hXb : (X.1.restrictGroup ι).ContainsCompactType b.obj) :
      Nonempty (a ≅ b) := by
    obtain ⟨J, _, huniq, hres⟩ := hEach a
    let s := JointRepresentation.isomorphismSetoid (K := A) (g := g)
    obtain ⟨f, hf⟩ := hXb
    exact hres b (((s.symm (huniq X hXa) : X.1.IsIsomorphic J.1).restrictGroup ι).exists_nonzero_intertwiner b.obj.ρ f hf)
  obtain ⟨e, he⟩ := exists_compactOccurrence_class_equiv ι Q P
    (fun a ↦ ⟨(hEach a).choose, (hEach a).choose_spec.1⟩) hP hXuniq hauniq
  refine ⟨e, he, ?_⟩
  intro d a X h
  rw [Equiv.trans_apply, ← h, Equiv.symm_apply_apply, he]

end Langlands.RealCoveringGroups
