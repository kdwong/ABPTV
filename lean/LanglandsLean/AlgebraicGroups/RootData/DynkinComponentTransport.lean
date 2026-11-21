import LanglandsLean.AlgebraicGroups.RootData.DynkinComponentIdeal

/-! # Simple ideals under an identification of simple root diagrams -/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RootData

/-- A map preserving a relation preserves its generated equivalence relation. -/
theorem eqvGen_of_relation_preserving {α β : Type*} {p : α → α → Prop}
    {q : β → β → Prop} (f : α → β) (hf : ∀ x y, p x y → q (f x) (f y))
    {x y : α} (h : Relation.EqvGen p x y) : Relation.EqvGen q (f x) (f y) := by
  induction h with
  | rel a b hab => exact Relation.EqvGen.rel _ _ (hf a b hab)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ hab hbc => exact Relation.EqvGen.trans _ _ _ hab hbc

private theorem eqvGen_iff_of_relEquiv {α β : Type*} {p : α → α → Prop}
    {q : β → β → Prop} (e : α ≃ β) (he : ∀ x y, p x y ↔ q (e x) (e y))
    (x y : α) : Relation.EqvGen p x y ↔ Relation.EqvGen q (e x) (e y) := by
  refine ⟨eqvGen_of_relation_preserving e (fun u v ↦ (he u v).mp), ?_⟩
  intro hxy
  have hs (u v : β) (huv : q u v) : p (e.symm u) (e.symm v) := by
    apply (he _ _).mpr
    simpa only [e.apply_symm_apply] using huv
  simpa only [e.symm_apply_apply] using eqvGen_of_relation_preserving e.symm hs hxy

set_option backward.isDefEq.respectTransparency false in
/-- An ideal of a split semisimple Lie algebra is determined by the
simple root spaces it contains.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem lieIdeal_eq_of_simpleRootSet_eq
    {F L : Type*} [Field F] [CharZero F] [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [IsKilling F L]
    (a : LieSubalgebra F L) [a.IsCartanSubalgebra] [IsTriangularizable F a L]
    (b : (IsKilling.rootSystem a).Base) (I J : LieIdeal F L)
    (h : ∀ i : b.support, (i : a.root) ∈ I.rootSet ↔ (i : a.root) ∈ J.rootSet) : I = J := by
  have hroots (i : a.root) : i ∈ I.rootSet ↔ i ∈ J.rootSet := by
    apply b.induction_reflect i
    · intro j hj
      exact (I.reflectionPerm_mem_rootSet_iff j j).trans
        (hj.trans (J.reflectionPerm_mem_rootSet_iff j j).symm)
    · intro j hj
      exact h ⟨j, hj⟩
    · intro j k hj _
      exact (I.reflectionPerm_mem_rootSet_iff j k).trans
        (hj.trans (J.reflectionPerm_mem_rootSet_iff j k).symm)
  have hr : I.rootSet (H := a) = J.rootSet (H := a) := Set.ext hroots
  apply (IsKilling.lieIdealOrderIso a).injective
  apply Subtype.ext
  change I.rootSpan = J.rootSpan
  rw [LieIdeal.rootSpan, LieIdeal.rootSpan, hr]

set_option backward.isDefEq.respectTransparency false in
/-- A bijection preserving Cartan pairings between a prescribed set of
vertices and a base of a split semisimple Lie algebra identifies each
component of the prescribed diagram with a unique simple ideal.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_unique_atom_of_dynkinComponent_of_pairing
    {F L ι M N : Type*} [Field F] [CharZero F] [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [IsKilling F L]
    (a : LieSubalgebra F L) [a.IsCartanSubalgebra] [IsTriangularizable F a L]
    (b : (IsKilling.rootSystem a).Base)
    [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    (P : RootPairing ι F M N) (T : Set ι) (e : T ≃ b.support)
    (he : ∀ x y : T, (IsKilling.rootSystem a).pairing (e x) (e y) = P.pairing x y)
    (i : T) :
    ∃! I : LieIdeal F L, IsAtom I ∧ ∀ j : T,
      ((e j : b.support) : a.root) ∈ I.rootSet ↔
        Relation.EqvGen (fun x y : T ↦ x ≠ y ∧ P.pairing x y ≠ 0) i j := by
  let p := fun x y : T ↦ x ≠ y ∧ P.pairing x y ≠ 0
  let q := fun x y : b.support ↦ x ≠ y ∧ (IsKilling.rootSystem a).pairing x y ≠ 0
  have h (x y : T) : p x y ↔ q (e x) (e y) := by
    change (_ ∧ P.pairing x y ≠ 0) ↔ (_ ∧ (IsKilling.rootSystem a).pairing (e x) (e y) ≠ 0)
    rw [he, e.injective.ne_iff]
  have heq := eqvGen_iff_of_relEquiv e h
  obtain ⟨I, ⟨hI, hroots⟩, huniq⟩ := exists_unique_atom_rootSet_eq_dynkinComponent a b (e i)
  refine ⟨I, ⟨hI, fun j ↦ (hroots (e j)).trans (heq i j).symm⟩, ?_⟩
  intro J hJ
  refine huniq J ⟨hJ.1, ?_⟩
  intro k
  obtain ⟨j, rfl⟩ := e.surjective k
  exact (hJ.2 j).trans (heq i j)

set_option backward.isDefEq.respectTransparency false in
/-- A pairing-preserving identification with the simple roots induces
a bijection from the Dynkin components to the minimal nonzero ideals.
For each component, the associated ideal contains exactly the simple
root spaces of that component.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_equiv_dynkinComponents_simpleIdeals_of_pairing
    {F L ι M N : Type*} [Field F] [CharZero F] [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [IsKilling F L]
    (a : LieSubalgebra F L) [a.IsCartanSubalgebra] [IsTriangularizable F a L]
    (b : (IsKilling.rootSystem a).Base)
    [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    (P : RootPairing ι F M N) (T : Set ι) (e : T ≃ b.support)
    (he : ∀ x y : T, (IsKilling.rootSystem a).pairing (e x) (e y) = P.pairing x y) :
    let p := fun x y : T ↦ x ≠ y ∧ P.pairing x y ≠ 0
    let s := Relation.EqvGen.setoid p
    ∃ f : Quotient s ≃ {I : LieIdeal F L // IsAtom I},
      ∀ i j : T, ((e j : b.support) : a.root) ∈ (f (Quotient.mk s i)).val.rootSet ↔
        Relation.EqvGen p i j := by
  classical
  intro p s
  choose I hI huniq using exists_unique_atom_of_dynkinComponent_of_pairing a b P T e he
  let F₀ (i : T) : {I : LieIdeal F L // IsAtom I} := ⟨I i, (hI i).1⟩
  have hroot (i j : T) : ((e j : b.support) : a.root) ∈ (F₀ i).val.rootSet ↔
      Relation.EqvGen p i j := (hI i).2 j
  let f := Quotient.lift F₀ (fun i j (hij : Relation.EqvGen p i j) ↦ by
    apply Subtype.ext
    apply (huniq j (I i))
    refine ⟨(hI i).1, fun k ↦ (hroot i k).trans ?_⟩
    exact ⟨fun h ↦ Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hij) h,
      fun h ↦ Relation.EqvGen.trans _ _ _ hij h⟩) (s := s)
  have hfi : Function.Injective f := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro i j (h : F₀ i = F₀ j)
    apply Quotient.sound
    apply (hroot i j).mp
    rw [h]
    exact (hroot j j).mpr (Relation.EqvGen.refl j)
  have hfs : Function.Surjective f := by
    intro A
    obtain ⟨k, hk⟩ := exists_dynkinComponent_rootSet_eq_of_isAtom a b A.val A.property
    let i := e.symm k
    let q := fun x y : b.support ↦ x ≠ y ∧ (IsKilling.rootSystem a).pairing x y ≠ 0
    have hrel (x y : T) : p x y ↔ q (e x) (e y) := by
      change (_ ∧ P.pairing x y ≠ 0) ↔ (_ ∧ (IsKilling.rootSystem a).pairing (e x) (e y) ≠ 0)
      rw [he, e.injective.ne_iff]
    refine ⟨Quotient.mk s i, Subtype.ext ?_⟩
    change I i = A.val
    symm
    apply huniq i A.val
    refine ⟨A.property, fun j ↦ (hk (e j)).trans ?_⟩
    simpa only [i, e.apply_symm_apply] using (eqvGen_iff_of_relEquiv e hrel i j).symm
  exact ⟨Equiv.ofBijective f ⟨hfi, hfs⟩, hroot⟩

end Langlands.RootData
