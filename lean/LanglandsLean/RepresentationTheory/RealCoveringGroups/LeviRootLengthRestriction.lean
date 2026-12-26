import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic
import TauCeti.LinearAlgebra.RootSystem.RankTwo

/-! # Root lengths on connected Levi subdiagrams -/

noncomputable section

namespace Langlands.RootData

variable {A A' V W V' W' : Type*}
  [Finite A'] [Nonempty A'] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup V'] [Module ℝ V'] [AddCommGroup W'] [Module ℝ W']
  (P : RootPairing A ℝ V W) (Q : RootPairing A' ℝ V' W')
  [P.IsCrystallographic]
  [Q.IsCrystallographic] [Q.IsReduced] [Q.IsIrreducible]
  (Δ : P.Base) (Δ' : Q.Base) (s : Δ'.support ↪ Δ.support)
  (hpair : ∀ i j : Δ'.support, Q.pairingIn ℤ i j = P.pairingIn ℤ (s i) (s j))
  (B : P.RootPositiveForm ℤ) (B' : Q.RootPositiveForm ℤ)

include hpair in
/-- Preservation of the Cartan entries on a connected simple subdiagram
makes the squared lengths in that subdiagram proportional to the
intrinsic squared lengths.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem rootLength_mul_eq_of_subdiagram (i j : Δ'.support) :
    B.rootLength (s i) * B'.rootLength j = B.rootLength (s j) * B'.rootLength i := by
  have hstep {i j : Δ'.support} (hij : (TauCeti.diagramGraph Δ'.cartanMatrix).Adj i j) :
      B.rootLength (s i) * B'.rootLength j = B.rootLength (s j) * B'.rootLength i := by
    have hne : Q.pairingIn ℤ i j ≠ 0 := (TauCeti.diagramGraph_adj.mp hij).2.1
    have h := B.pairingIn_mul_eq_pairingIn_mul_swap (s i) (s j)
    rw [← hpair i j, ← hpair j i] at h
    have h' := B'.pairingIn_mul_eq_pairingIn_mul_swap i j
    apply mul_left_cancel₀ hne
    calc
      Q.pairingIn ℤ i j * (B.rootLength (s i) * B'.rootLength j) =
          B.rootLength (s i) * (Q.pairingIn ℤ i j * B'.rootLength j) := by ring
      _ = B.rootLength (s i) * (Q.pairingIn ℤ j i * B'.rootLength i) := by rw [h']
      _ = (Q.pairingIn ℤ j i * B.rootLength (s i)) * B'.rootLength i := by ring
      _ = Q.pairingIn ℤ i j * (B.rootLength (s j) * B'.rootLength i) := by rw [h]; ring
  obtain ⟨p⟩ := (TauCeti.connected_diagramGraph_cartanMatrix Δ').preconnected i j
  induction p with
  | nil => rfl
  | @cons a b c hab p ih =>
    apply mul_right_cancel₀ (B'.rootLength_pos b).ne'
    calc
      (B.rootLength (s a) * B'.rootLength c) * B'.rootLength b =
          (B.rootLength (s a) * B'.rootLength b) * B'.rootLength c := by ring
      _ = (B.rootLength (s b) * B'.rootLength a) * B'.rootLength c := by rw [hstep hab]
      _ = (B.rootLength (s b) * B'.rootLength c) * B'.rootLength a := by ring
      _ = (B.rootLength (s c) * B'.rootLength b) * B'.rootLength a := by rw [ih]
      _ = (B.rootLength (s c) * B'.rootLength a) * B'.rootLength b := by ring

include hpair in
/-- If the prescribed subdiagram contains an ambient long simple root,
its intrinsically long simple roots are exactly its ambient long
simple roots.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem maximal_rootLength_iff_of_subdiagram_of_exists_long
    (hex : ∃ i : Δ'.support, ∀ j, B.rootLength j ≤ B.rootLength (s i))
    (i : Δ'.support) :
    (∀ j, B'.rootLength j ≤ B'.rootLength i) ↔
      ∀ j, B.rootLength j ≤ B.rootLength (s i) := by
  have hle (i j : Δ'.support) :
      B'.rootLength i ≤ B'.rootLength j ↔ B.rootLength (s i) ≤ B.rootLength (s j) := by
    have he := rootLength_mul_eq_of_subdiagram P Q Δ Δ' s hpair B B' i j
    constructor
    · intro h
      apply le_of_mul_le_mul_right _ (B'.rootLength_pos j)
      rw [he]
      exact mul_le_mul_of_nonneg_left h (B.rootLength_pos (s j)).le
    · intro h
      apply le_of_mul_le_mul_left _ (B.rootLength_pos (s j))
      rw [← he]
      exact mul_le_mul_of_nonneg_right h (B'.rootLength_pos j).le
  constructor
  · intro h j
    obtain ⟨k, hk⟩ := hex
    exact (hk j).trans ((hle k i).mp (h k))
  · intro h j
    obtain ⟨k, hk, he⟩ := B'.exists_mem_support_rootLength_eq Δ' j
    rw [he]
    exact (hle ⟨k, hk⟩ i).mpr (h (s ⟨k, hk⟩))

private theorem exists_pairingIn_support_neg_three
    {A V W : Type*} [Finite A] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (P : RootPairing A ℝ V W) [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    (Δ : P.Base) (h : P.IsG2) :
    ∃ i j : Δ.support, P.pairingIn ℤ i j = -3 := by
  obtain ⟨e, he⟩ : ∃ e : Δ.support ≃ Fin 2, ∀ i j,
      Δ.cartanMatrix i j = (!![2, -1; -3, 2] : Matrix (Fin 2) (Fin 2) ℤ) (e i) (e j) := by
    obtain ⟨e, he⟩ := (TauCeti.hasCartanType_iff Δ .G2).mp
      (TauCeti.hasCartanType_G2_of_isG2 h Δ)
    exact ⟨e, fun i j ↦ by rw [he i j, TauCeti.DynkinType.cartanMatrix_G2_eq]; rfl⟩
  refine ⟨e.symm 1, e.symm 0, ?_⟩
  have hentry := he (e.symm 1) (e.symm 0)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hentry
  simpa [RootPairing.Base.cartanMatrixIn_def] using hentry

omit [Nonempty A'] in
include hpair in
/-- A retained component of type G₂ forces the ambient irreducible
root system to have type G₂.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem isG2_ambient_of_subdiagram [P.IsReduced] [P.IsIrreducible] (h : Q.IsG2) : P.IsG2 := by
  obtain ⟨i, j, h₃⟩ := exists_pairingIn_support_neg_three Q Δ' h
  exact (P.isG2_iff).mpr ⟨s i, s j, (hpair i j).symm.trans h₃⟩

omit [Nonempty A'] in
include hpair in
/-- If the ambient system has type G₂, a retained component either
has type G₂ or has one simple root. In either case all its simple
roots have the metaplectic parity of a connected cover.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem isG2_or_maximal_rootLength_of_ambient_isG2 [Finite A] (h : P.IsG2)
    (i : Δ'.support) : Q.IsG2 ∨ ∀ j, B'.rootLength j ≤ B'.rootLength i := by
  classical
  let : P.IsG2 := h
  by_cases hs : Function.Surjective s
  · left
    obtain ⟨a, b, h₃⟩ := exists_pairingIn_support_neg_three P Δ h
    obtain ⟨a', ha⟩ := hs a
    obtain ⟨b', hb⟩ := hs b
    exact (Q.isG2_iff).mpr ⟨a', b', by rw [hpair, ha, hb, h₃]⟩
  · right
    have hcard : Fintype.card Δ.support = 2 := by
      rw [Fintype.card_coe]
      exact RootPairing.IsG2.card_base_support_eq_two Δ
    have hle := Fintype.card_le_of_injective s s.injective
    have hn : Fintype.card Δ'.support ≠ Fintype.card Δ.support := fun h ↦
      hs ((Fintype.bijective_iff_injective_and_card s).mpr ⟨s.injective, h⟩).2
    have hsub : Subsingleton Δ'.support := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    intro j
    obtain ⟨k, hk, he⟩ := B'.exists_mem_support_rootLength_eq Δ' j
    have he' : (⟨k, hk⟩ : Δ'.support) = i := hsub.allEq _ _
    rw [he, show k = i.val from congrArg Subtype.val he']

include hpair in
/-- A retained component with an ambient metaplectic simple root has
the same metaplectic simple roots intrinsically and in the ambient system.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem metaplectic_simpleRoot_iff_of_subdiagram [Finite A] [P.IsReduced] [P.IsIrreducible]
    (hex : ∃ i : Δ'.support, P.IsG2 ∨ ∀ j, B.rootLength j ≤ B.rootLength (s i))
    (i : Δ'.support) :
    (Q.IsG2 ∨ ∀ j, B'.rootLength j ≤ B'.rootLength i) ↔
      (P.IsG2 ∨ ∀ j, B.rootLength j ≤ B.rootLength (s i)) := by
  by_cases h : P.IsG2
  · exact iff_of_true (isG2_or_maximal_rootLength_of_ambient_isG2 P Q Δ Δ' s hpair B' h i) (Or.inl h)
  · have hQ : ¬ Q.IsG2 := fun hQ ↦ h (isG2_ambient_of_subdiagram P Q Δ Δ' s hpair hQ)
    simp only [h, hQ, false_or] at hex ⊢
    exact maximal_rootLength_iff_of_subdiagram_of_exists_long P Q Δ Δ' s hpair B B' hex i

end Langlands.RootData
