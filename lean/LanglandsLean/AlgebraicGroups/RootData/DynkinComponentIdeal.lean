import Mathlib.Algebra.Lie.Weights.IsSimple
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

/-! # Simple ideals attached to the components of a Dynkin diagram -/

noncomputable section

open LieAlgebra LieModule Module.End

namespace Langlands.RootData

variable {F L : Type*} [Field F] [CharZero F] [LieRing L] [LieAlgebra F L]
  [FiniteDimensional F L] [IsKilling F L]
  (a : LieSubalgebra F L) [a.IsCartanSubalgebra] [IsTriangularizable F a L]
  (b : (IsKilling.rootSystem a).Base)

local notation "dynkinEdge" => fun (i j : b.support) ↦
  i ≠ j ∧ RootPairing.pairing (IsKilling.rootSystem a) i j ≠ 0

set_option backward.isDefEq.respectTransparency false in
private theorem exists_simpleRoot_mem_rootSet (J : LieIdeal F L) (hJ : J ≠ ⊥) :
    ∃ k : b.support, (k : a.root) ∈ J.rootSet := by
  classical
  have hroot : ∃ j : a.root, j ∈ J.rootSet := by
    by_contra! h
    apply hJ
    have hz : J.rootSpan (H := a) = ⊥ := by
      rw [LieIdeal.rootSpan, show J.rootSet (H := a) = ∅ from Set.eq_empty_iff_forall_notMem.mpr h,
        Set.image_empty, Submodule.span_empty]
    apply (IsKilling.lieIdealOrderIso a).injective
    rw [map_bot]
    apply Subtype.ext
    exact hz
  obtain ⟨j, hj⟩ := hroot
  by_contra! h
  have hall (l : a.root) : l ∉ J.rootSet := by
    apply b.induction_reflect l
    · intro x hx
      exact fun he ↦ hx ((J.reflectionPerm_mem_rootSet_iff x x).mp he)
    · intro x hx
      exact h ⟨x, hx⟩
    · intro x y hx _
      exact fun he ↦ hx ((J.reflectionPerm_mem_rootSet_iff x y).mp he)
  exact hall j hj

set_option backward.isDefEq.respectTransparency false in
/-- Every component of the Dynkin diagram of a base determines a simple
ideal. Its simple roots are exactly the vertices of that component.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_atom_rootSet_eq_dynkinComponent (i : b.support) :
    ∃ I : LieIdeal F L, IsAtom I ∧ ∀ j : b.support,
      (j : a.root) ∈ I.rootSet ↔ Relation.EqvGen dynkinEdge i j := by
  classical
  let C : Set b.support := {j | Relation.EqvGen dynkinEdge i j}
  let q : Submodule F (Module.Dual F a) := Submodule.span F (((IsKilling.rootSystem a).root ∘ (↑)) '' C)
  have hq (j : b.support) : (IsKilling.rootSystem a).root j ∈ q ↔ j ∈ C := by
    refine ⟨fun hj ↦ ?_, fun hj ↦ Submodule.subset_span ⟨j, hj, rfl⟩⟩
    by_contra h
    exact b.linearIndepOn_root.linearIndependent.notMem_span_image h hj
  have hi : (IsKilling.rootSystem a).root i ∈ q := (hq i).mpr (Relation.EqvGen.refl i)
  have hc (j : b.support) (hj : j ∉ C) : q ≤ LinearMap.ker ((IsKilling.rootSystem a).coroot' j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, hk, rfl⟩
    change (IsKilling.rootSystem a).coroot' j ((IsKilling.rootSystem a).root k) = 0
    rw [(IsKilling.rootSystem a).root_coroot'_eq_pairing]
    by_contra h
    have hkj : k ≠ j := fun e ↦ hj (e ▸ hk)
    exact hj (Relation.EqvGen.trans i k j hk (Relation.EqvGen.rel k j ⟨hkj, h⟩))
  have hInv : ∀ j, q ∈ invtSubmodule ((IsKilling.rootSystem a).reflection j).toLinearMap := by
    rw [← b.forall_mem_support_invtSubmodule_iff]
    intro j hj
    let k : b.support := ⟨j, hj⟩
    apply (mem_invtSubmodule _).mpr
    intro x hx
    rw [Submodule.mem_comap, LinearEquiv.coe_coe, RootPairing.reflection_apply]
    apply q.sub_mem hx
    by_cases hk : k ∈ C
    · exact q.smul_mem _ ((hq k).mpr hk)
    · rw [show (IsKilling.rootSystem a).coroot' j x = 0 from hc k hk hx, zero_smul]
      exact q.zero_mem
  let I := IsKilling.invtSubmoduleToLieIdeal q hInv
  have hI (j : a.root) : j ∈ I.rootSet ↔ (IsKilling.rootSystem a).root j ∈ q :=
    IsKilling.mem_rootSet_invtSubmoduleToLieIdeal q hInv
  have hle (J : LieIdeal F L) (hJI : J ≤ I) (hJ : J ≠ ⊥) : I ≤ J := by
    obtain ⟨k, hk⟩ := exists_simpleRoot_mem_rootSet a b J hJ
    have hkI : (k : a.root) ∈ I.rootSet := fun x hx ↦ hJI (hk hx)
    have hkC : Relation.EqvGen dynkinEdge i k := (hq k).mp ((hI k).mp hkI)
    have hstep (u v : b.support) (huv : (IsKilling.rootSystem a).pairing u v ≠ 0)
        (hu : (u : a.root) ∈ J.rootSet) : (v : a.root) ∈ J.rootSet := by
      apply J.rootSpace_le_of_apply_coroot_ne_zero hu
      simpa only [IsKilling.rootSystem_pairing_apply] using mt (IsKilling.rootSystem a).pairing_eq_zero_iff.mp huv
    have hpath (u v : b.support) (huv : Relation.EqvGen dynkinEdge u v) :
        ((u : a.root) ∈ J.rootSet ↔ (v : a.root) ∈ J.rootSet) := by
      induction huv with
      | rel u v h =>
        exact ⟨hstep u v h.2, hstep v u (mt (IsKilling.rootSystem a).pairing_eq_zero_iff.mp h.2)⟩
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have hs' : q ≤ J.rootSpan (H := a) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u, hu, rfl⟩
      have huJ := (hpath i u hu).mp ((hpath i k hkC).mpr hk)
      exact Submodule.subset_span ⟨u, huJ, rfl⟩
    apply (IsKilling.lieIdealOrderIso a).le_iff_le.mp
    let Q : (IsKilling.rootSystem a).invtRootSubmodule :=
      ⟨q, (IsKilling.rootSystem a).mem_invtRootSubmodule_iff.mpr hInv⟩
    change (IsKilling.invtSubmoduleToLieIdeal Q.1 hInv).toInvtRootSubmodule ≤ J.toInvtRootSubmodule
    rw [IsKilling.lieIdealOrderIso_right_inv Q hInv]
    exact hs'
  refine ⟨I, ⟨?_, ?_⟩, fun j ↦ (hI j).trans (hq j)⟩
  · intro e
    have hz : (i : a.root) ∈ (⊥ : LieIdeal F L).rootSet := e ▸ (hI i).mpr hi
    obtain ⟨X, hX, hn⟩ := i.1.1.exists_ne_zero
    exact hn ((LieSubmodule.mem_bot X).mp (hz hX))
  · intro J hJI
    by_contra hJ
    exact hJI.not_ge (hle J hJI.le hJ)

set_option backward.isDefEq.respectTransparency false in
/-- A Dynkin component determines exactly one simple ideal with the
given set of simple roots.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_unique_atom_rootSet_eq_dynkinComponent (i : b.support) :
    ∃! I : LieIdeal F L, IsAtom I ∧ ∀ j : b.support,
      (j : a.root) ∈ I.rootSet ↔ Relation.EqvGen dynkinEdge i j := by
  obtain ⟨I, hI, hrootI⟩ := exists_atom_rootSet_eq_dynkinComponent a b i
  refine ⟨I, ⟨hI, hrootI⟩, fun J ⟨hJ, hrootJ⟩ ↦ ?_⟩
  by_contra hJI
  have hd := hJ.disjoint_of_ne hI hJI
  have hiI := (hrootI i).mpr (Relation.EqvGen.refl i)
  have hiJ := (hrootJ i).mpr (Relation.EqvGen.refl i)
  obtain ⟨X, hX, hn⟩ := i.1.1.exists_ne_zero
  exact hn ((LieSubmodule.mem_bot X).mp (hd.le_bot ⟨hiJ hX, hiI hX⟩))

set_option backward.isDefEq.respectTransparency false in
/-- The simple roots in a minimal nonzero ideal form one full Dynkin
component.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_dynkinComponent_rootSet_eq_of_isAtom (J : LieIdeal F L) (hJ : IsAtom J) :
    ∃ i : b.support, ∀ j : b.support,
      (j : a.root) ∈ J.rootSet ↔ Relation.EqvGen dynkinEdge i j := by
  obtain ⟨i, hi⟩ := exists_simpleRoot_mem_rootSet a b J hJ.ne_bot
  obtain ⟨I, hI, hroots⟩ := exists_atom_rootSet_eq_dynkinComponent a b i
  have hJI : J = I := by
    by_contra hne
    have hd := hJ.disjoint_of_ne hI hne
    have hiI := (hroots i).mpr (Relation.EqvGen.refl i)
    obtain ⟨X, hX, hn⟩ := i.1.1.exists_ne_zero
    exact hn ((LieSubmodule.mem_bot X).mp (hd.le_bot ⟨hi hX, hiI hX⟩))
  exact ⟨i, hJI.symm ▸ hroots⟩

end Langlands.RootData
