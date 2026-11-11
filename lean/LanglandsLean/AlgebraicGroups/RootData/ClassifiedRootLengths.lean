import LanglandsLean.AlgebraicGroups.RootData.IrreducibleRootClassification
import TauCeti.LinearAlgebra.RootSystem.RankTwo
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic

/-!
# Root lengths and the G2 distinction from the original Cartan type

Home node: root_data.classified_root_lengths.
The original base, its connected diagram, and the existing root-positive
form are retained. Draft: verification is deferred.
-/

noncomputable section

open Module RootPairing
open scoped Classical

namespace Langlands.RootData

variable {ι V N : Type*} [Fintype ι] [Nonempty ι]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ V N)
  [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
  (Δ : P.Base)

/-- Simply laced Cartan type forces equality of all original root lengths.

Blueprint: root_data.classified_root_lengths
-/
theorem rootLength_eq_of_hasCartanType_isSimplyLaced
    {t : TauCeti.DynkinType} (ht : TauCeti.HasCartanType P Δ t)
    (hs : t.IsSimplyLaced) (B : P.RootPositiveForm ℤ) (i j : ι) :
    B.rootLength i = B.rootLength j := by
  classical
  obtain ⟨e, he⟩ := (TauCeti.hasCartanType_iff Δ t).mp ht
  have hsym (a b : Δ.support) : Δ.cartanMatrix a b = Δ.cartanMatrix b a := by
    rw [he a b, he b a]
    exact (hs.isSymm_cartanMatrix.apply (e a) (e b)).symm
  have hedge {a b : Δ.support}
      (hab : (TauCeti.diagramGraph Δ.cartanMatrix).Adj a b) :
      B.rootLength a = B.rootLength b := by
    have hne := (TauCeti.diagramGraph_adj.mp hab).2.1
    have h := (B.pairingIn_mul_eq_pairingIn_mul_swap a b).symm
    change Δ.cartanMatrix a b * B.rootLength b =
      Δ.cartanMatrix b a * B.rootLength a at h
    rw [← hsym a b] at h
    exact (mul_left_cancel₀ hne h).symm
  have hsimple (a b : Δ.support) : B.rootLength a = B.rootLength b := by
    obtain ⟨p⟩ := (TauCeti.connected_diagramGraph_cartanMatrix Δ).preconnected a b
    induction p with
    | nil => rfl
    | @cons a b c hab p ih => exact (hedge hab).trans ih
  obtain ⟨a, ha, hia⟩ := B.exists_mem_support_rootLength_eq Δ i
  obtain ⟨b, hb, hjb⟩ := B.exists_mem_support_rootLength_eq Δ j
  exact hia.trans ((hsimple ⟨a, ha⟩ ⟨b, hb⟩).trans hjb.symm)

/-- In a simply laced component, every original root is long and no
strictly shorter root occurs.

Blueprint: root_data.classified_root_lengths
-/
theorem maximal_rootLength_of_hasCartanType_isSimplyLaced
    {t : TauCeti.DynkinType} (ht : TauCeti.HasCartanType P Δ t)
    (hs : t.IsSimplyLaced) (B : P.RootPositiveForm ℤ) :
    ∀ i j, B.rootLength j ≤ B.rootLength i := by
  intro i j
  exact (rootLength_eq_of_hasCartanType_isSimplyLaced P Δ ht hs B j i).le

/-- The original base has Cartan type G2 precisely when the existing
root-pairing predicate `IsG2` holds.

Blueprint: root_data.classified_root_lengths
-/
theorem hasCartanType_G2_iff : TauCeti.HasCartanType P Δ .G2 ↔ P.IsG2 :=
  TauCeti.hasCartanType_G2_iff_isG2 Δ

/-- Every other valid classified component satisfies the existing
not-G2 predicate needed in the rank-two short-root comparisons.

Blueprint: root_data.classified_root_lengths
-/
theorem isNotG2_of_hasCartanType_ne_G2
    {t : TauCeti.DynkinType} (hv : t.Valid)
    (ht : TauCeti.HasCartanType P Δ t) (hne : t ≠ .G2) : P.IsNotG2 := by
  apply (RootPairing.not_isG2_iff_isNotG2 P).mp
  intro hG2
  obtain ⟨s, hs, hu⟩ := TauCeti.existsUnique_dynkinType Δ
  have ht' : t = s := hu t ⟨hv, ht⟩
  have hG2' : TauCeti.DynkinType.G2 = s := hu .G2
    ⟨by simp, (hasCartanType_G2_iff P Δ).mpr hG2⟩
  exact hne (ht'.trans hG2'.symm)

end Langlands.RootData
