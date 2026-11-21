import LanglandsLean.AlgebraicGroups.RootData.CoordinateRootDatumBaseChange
import LanglandsLean.AlgebraicGroups.RootData.StandardRootSets
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.B.Datum
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.C.Datum
import Mathlib.Tactic.Module

/-!
# Classical coordinates of the actual integral B and C root data

Home node: root_data.classical_root_datum_coordinates.
The coordinate basis consists of the original integral classical weights,
cast entrywise to the real field. The root-set equalities are conclusions.
Draft: verification is deferred until the entire remaining proof is written.
-/

noncomputable section

open Module Set Matrix
open scoped BigOperators Classical

namespace Langlands.RootData

private abbrev realVec {I : Type*} (x : I → ℤ) : I → ℝ := fun i ↦ x i

private theorem piAlgebraMap_eq_realVec {I : Type*} (x : I → ℤ) :
    Pi.algebraMap I ℤ ℝ x = realVec x := by
  ext i
  simp [TauCeti.piAlgebraMap_apply, realVec]

private theorem realVec_add {I : Type*} (x y : I → ℤ) :
    realVec (x + y) = realVec x + realVec y := by
  ext i
  simp [realVec]

private theorem realVec_neg {I : Type*} (x : I → ℤ) :
    realVec (-x) = -realVec x := by
  ext i
  simp [realVec]

private theorem realVec_sub {I : Type*} (x y : I → ℤ) :
    realVec (x - y) = realVec x - realVec y := by
  simp only [sub_eq_add_neg, realVec_add, realVec_neg]

private theorem realVec_zsmul {I : Type*} (a : ℤ) (x : I → ℤ) :
    realVec (a • x) = (a : ℝ) • realVec x := by
  ext i
  simp [realVec]

private theorem exists_basis_of_biorthogonal {I : Type*} [Fintype I]
    (w v : I → (I → ℝ)) (d : ℝ) (hd : d ≠ 0)
    (h : ∀ i j, w i ⬝ᵥ v j = if i = j then d else 0) :
    ∃ e : Basis I ℝ (I → ℝ), ∀ i, e i = w i := by
  classical
  have hw : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hj := congrArg (fun x ↦ x ⬝ᵥ v j) hc
    simp only [sum_dotProduct, smul_dotProduct, h, zero_dotProduct] at hj
    have hz : c j * d = 0 := by simpa using hj
    exact (mul_eq_zero.mp hz).resolve_right hd
  refine ⟨basisOfPiSpaceOfLinearIndependent hw, ?_⟩
  intro i
  exact congrFun (coe_basisOfPiSpaceOfLinearIndependent hw) i

private theorem exists_typeB_weight_basis (n : ℕ) :
    ∃ e : Basis (Fin n) ℝ (Fin n → ℝ),
      ∀ i, e i = realVec (TauCeti.DynkinType.TypeB.weight n i) := by
  apply exists_basis_of_biorthogonal
    (fun i : Fin n ↦ realVec (TauCeti.DynkinType.TypeB.weight n i))
    (fun j : Fin n ↦ realVec (TauCeti.DynkinType.TypeB.coweight n j)) 2 (by norm_num)
  intro i j
  have h := TauCeti.DynkinType.TypeB.weight_dotProduct_coweight
    (n := n) (a := i) (b := j) i.isLt
  simpa [realVec, dotProduct, Fin.ext_iff] using
    congrArg (fun z : ℤ ↦ (z : ℝ)) h

private theorem exists_typeC_weight_basis (n : ℕ) :
    ∃ e : Basis (Fin n) ℝ (Fin n → ℝ),
      ∀ i, e i = realVec (TauCeti.DynkinType.TypeC.weight n i) := by
  apply exists_basis_of_biorthogonal
    (fun i : Fin n ↦ realVec (TauCeti.DynkinType.TypeC.weight n i))
    (fun j : Fin n ↦ realVec (TauCeti.DynkinType.TypeC.coweight n j)) 1 (by norm_num)
  intro i j
  have h := TauCeti.DynkinType.TypeC.weight_dotProduct_coweight
    (n := n) (a := i) (c := j) i.isLt
  simpa [realVec, dotProduct, Fin.ext_iff] using
    congrArg (fun z : ℤ ↦ (z : ℝ)) h

private theorem exists_typeB_signed_index {n : ℕ} (i : Fin n) (ε : ℝ)
    (hε : ε = 1 ∨ ε = -1) :
    ∃ u : Fin (2 * n), TauCeti.DynkinType.TypeB.axis u = i ∧
      (TauCeti.DynkinType.TypeB.sgn u : ℝ) = ε := by
  rcases hε with rfl | rfl
  · refine ⟨⟨i, by omega⟩, ?_, ?_⟩ <;>
      simp [TauCeti.DynkinType.TypeB.axis, TauCeti.DynkinType.TypeB.sgn, i.isLt]
  · refine ⟨⟨n + i, by omega⟩, ?_, ?_⟩ <;>
      simp [TauCeti.DynkinType.TypeB.axis, TauCeti.DynkinType.TypeB.sgn,
        show ¬n + (i : ℕ) < n by omega]

private theorem typeB_signedWeight_eq {n : ℕ}
    (e : Basis (Fin n) ℝ (Fin n → ℝ))
    (he : ∀ i, e i = realVec (TauCeti.DynkinType.TypeB.weight n i))
    (u : Fin (2 * n)) :
    realVec (TauCeti.DynkinType.TypeB.signedWeight u) =
      (TauCeti.DynkinType.TypeB.sgn u : ℝ) •
        e ⟨TauCeti.DynkinType.TypeB.axis u, TauCeti.DynkinType.TypeB.axis_lt u⟩ := by
  rw [TauCeti.DynkinType.TypeB.signedWeight_def, realVec_zsmul, he]

/-- The real extension of the original type B datum has the standard
roots and ordered simple roots in its basis of classical weights.

Blueprint: root_data.classical_root_datum_coordinates
-/
theorem exists_based_rootSetB_typeB_coordinateBaseChange (n : ℕ) :
    ∃ e : Basis (Fin n) ℝ (Fin n → ℝ),
      Set.range (TauCeti.rootPairingBaseChange ℝ
        (TauCeti.DynkinType.typeBSimplyConnectedRootDatum n)
        (TauCeti.DynkinType.toLinearMap_typeBSimplyConnectedRootDatum (n := n))).root =
          rootSetB e ∧
      ∀ i : Fin n, (TauCeti.rootPairingBaseChange ℝ
        (TauCeti.DynkinType.typeBSimplyConnectedRootDatum n)
        (TauCeti.DynkinType.toLinearMap_typeBSimplyConnectedRootDatum (n := n))).root
          (TauCeti.DynkinType.typeBSimpleIndex n i) =
        if (i : ℕ) + 1 < n then e i - e (Order.succ i) else e i := by
  classical
  obtain ⟨e, he⟩ := exists_typeB_weight_basis n
  let Q := TauCeti.DynkinType.typeBSimplyConnectedRootDatum n
  let P := TauCeti.rootPairingBaseChange ℝ Q
    (TauCeti.DynkinType.toLinearMap_typeBSimplyConnectedRootDatum (n := n))
  have hrange (x : Fin n → ℝ) : x ∈ range P.root ↔
      ∃ u v : Fin (2 * n), TauCeti.DynkinType.TypeB.IsPair u v ∧
        x = realVec (TauCeti.DynkinType.TypeB.rootOfPair u v) := by
    constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨u, v, huv, h⟩ :=
        TauCeti.DynkinType.mem_range_root_typeBSimplyConnectedRootDatum_iff.mp
          (show Q.root k ∈ range Q.root from ⟨k, rfl⟩)
      refine ⟨u, v, huv, ?_⟩
      simpa only [P, TauCeti.root_rootPairingBaseChange, piAlgebraMap_eq_realVec]
        using congrArg realVec h
    · rintro ⟨u, v, huv, rfl⟩
      obtain ⟨k, hk⟩ :=
        TauCeti.DynkinType.mem_range_root_typeBSimplyConnectedRootDatum_iff.mpr
          ⟨u, v, huv, rfl⟩
      refine ⟨k, ?_⟩
      simpa only [P, TauCeti.root_rootPairingBaseChange, piAlgebraMap_eq_realVec]
        using congrArg realVec hk
  refine ⟨e, ?_, ?_⟩
  swap
  · intro i
    change P.root (TauCeti.DynkinType.typeBSimpleIndex n i) = _
    rw [TauCeti.root_rootPairingBaseChange, TauCeti.DynkinType.root_typeBSimpleIndex,
      piAlgebraMap_eq_realVec]
    have hi := i.isLt
    by_cases h : (i : ℕ) + 1 < n
    · have hs := Fin.val_orderSucc_of_lt (i := i) h
      rw [if_pos h, he, he, hs, ← realVec_sub]
      congr 1
      funext k
      have hk := k.isLt
      simp only [Pi.sub_apply, TauCeti.DynkinType.TypeB.weight_apply, CartanMatrix.B,
        Matrix.of_apply, Fin.ext_iff]
      split_ifs <;> omega
    · rw [if_neg h, he]
      congr 1
      funext k
      have hk := k.isLt
      simp only [TauCeti.DynkinType.TypeB.weight_apply, CartanMatrix.B,
        Matrix.of_apply, Fin.ext_iff]
      split_ifs <;> omega
  ext x
  rw [hrange]
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    have hu := TauCeti.DynkinType.TypeB.sgn_eq_one_or_neg_one u
    have hv := TauCeti.DynkinType.TypeB.sgn_eq_one_or_neg_one v
    have hu' : (TauCeti.DynkinType.TypeB.sgn u : ℝ) = 1 ∨
        (TauCeti.DynkinType.TypeB.sgn u : ℝ) = -1 := by exact_mod_cast hu
    have hv' : (TauCeti.DynkinType.TypeB.sgn v : ℝ) = 1 ∨
        (TauCeti.DynkinType.TypeB.sgn v : ℝ) = -1 := by exact_mod_cast hv
    rcases eq_or_ne u v with rfl | huv'
    · exact Or.inl ⟨_, _, hu', by
        rw [TauCeti.DynkinType.TypeB.rootOfPair_self, typeB_signedWeight_eq e he]⟩
    · refine Or.inr ⟨⟨TauCeti.DynkinType.TypeB.axis u,
          TauCeti.DynkinType.TypeB.axis_lt u⟩,
        ⟨TauCeti.DynkinType.TypeB.axis v, TauCeti.DynkinType.TypeB.axis_lt v⟩,
        ?_, (TauCeti.DynkinType.TypeB.sgn u : ℝ),
        (TauCeti.DynkinType.TypeB.sgn v : ℝ), hu', hv', ?_⟩
      · intro h
        exact (huv.resolve_left huv') (congrArg Fin.val h)
      · rw [TauCeti.DynkinType.TypeB.rootOfPair_of_ne huv', realVec_add,
          typeB_signedWeight_eq e he, typeB_signedWeight_eq e he]
  · rintro (⟨i, ε, hε, rfl⟩ | ⟨i, j, hij, ε, η, hε, hη, rfl⟩)
    · obtain ⟨u, hui, huε⟩ := exists_typeB_signed_index i ε hε
      have hui' : (⟨TauCeti.DynkinType.TypeB.axis u,
          TauCeti.DynkinType.TypeB.axis_lt u⟩ : Fin n) = i := Fin.ext hui
      refine ⟨u, u, Or.inl rfl, ?_⟩
      rw [TauCeti.DynkinType.TypeB.rootOfPair_self, typeB_signedWeight_eq e he,
        huε, hui']
    · obtain ⟨u, hui, huε⟩ := exists_typeB_signed_index i ε hε
      obtain ⟨v, hvj, hvη⟩ := exists_typeB_signed_index j η hη
      have haxis : TauCeti.DynkinType.TypeB.axis u ≠
          TauCeti.DynkinType.TypeB.axis v := by
        rw [hui, hvj]
        exact fun h ↦ hij (Fin.ext h)
      have huv := TauCeti.DynkinType.TypeB.ne_of_axis_ne haxis
      have hui' : (⟨TauCeti.DynkinType.TypeB.axis u,
          TauCeti.DynkinType.TypeB.axis_lt u⟩ : Fin n) = i := Fin.ext hui
      have hvj' : (⟨TauCeti.DynkinType.TypeB.axis v,
          TauCeti.DynkinType.TypeB.axis_lt v⟩ : Fin n) = j := Fin.ext hvj
      refine ⟨u, v, Or.inr haxis, ?_⟩
      rw [TauCeti.DynkinType.TypeB.rootOfPair_of_ne huv, realVec_add,
        typeB_signedWeight_eq e he, typeB_signedWeight_eq e he, huε, hvη, hui', hvj']

/-- The real extension of the original type B datum has the standard
type B roots in its basis of classical weights.

Blueprint: root_data.classical_root_datum_coordinates
-/
theorem exists_rootSetB_typeB_coordinateBaseChange (n : ℕ) :
    ∃ e : Basis (Fin n) ℝ (Fin n → ℝ),
      Set.range (TauCeti.rootPairingBaseChange ℝ
        (TauCeti.DynkinType.typeBSimplyConnectedRootDatum n)
        (TauCeti.DynkinType.toLinearMap_typeBSimplyConnectedRootDatum (n := n))).root =
          rootSetB e := by
  obtain ⟨e, he, _⟩ := exists_based_rootSetB_typeB_coordinateBaseChange n
  exact ⟨e, he⟩

private theorem typeC_signedWeight_eq {n : ℕ}
    (e : Basis (Fin n) ℝ (Fin n → ℝ))
    (he : ∀ i, e i = realVec (TauCeti.DynkinType.TypeC.weight n i))
    (i : Fin n) (s : Bool) :
    realVec (TauCeti.DynkinType.TypeC.signedWeight (i, s)) =
      (if s then (-1 : ℝ) else 1) • e i := by
  cases s <;> simp [he, realVec_neg]

/-- The real extension of the original type-C datum has the standard
type-C roots in a basis made of its original classical weights.

Blueprint: root_data.classical_root_datum_coordinates
-/
theorem exists_based_rootSetC_typeC_coordinateBaseChange (n : ℕ) :
    ∃ e : Basis (Fin n) ℝ (Fin n → ℝ),
      Set.range (TauCeti.rootPairingBaseChange ℝ
        (TauCeti.DynkinType.typeCSimplyConnectedRootDatum n)
        (TauCeti.DynkinType.toLinearMap_typeCSimplyConnectedRootDatum (n := n))).root =
          rootSetC e ∧
      ∀ i : Fin n, (TauCeti.rootPairingBaseChange ℝ
        (TauCeti.DynkinType.typeCSimplyConnectedRootDatum n)
        (TauCeti.DynkinType.toLinearMap_typeCSimplyConnectedRootDatum (n := n))).root
          (TauCeti.DynkinType.typeCSimpleIndex n i) =
        if (i : ℕ) + 1 < n then e i - e (Order.succ i) else e i + e i := by
  classical
  obtain ⟨e, he⟩ := exists_typeC_weight_basis n
  let Q := TauCeti.DynkinType.typeCSimplyConnectedRootDatum n
  let P := TauCeti.rootPairingBaseChange ℝ Q
    (TauCeti.DynkinType.toLinearMap_typeCSimplyConnectedRootDatum (n := n))
  have hlt (a b : Fin n) (hab : a < b) (s : Bool) :
      P.root (TauCeti.DynkinType.typeCIndexEquiv n (a, b, s)) =
        (if s then (-1 : ℝ) else 1) • e a -
          (if s then (-1 : ℝ) else 1) • e b := by
    rw [TauCeti.root_rootPairingBaseChange,
      TauCeti.DynkinType.root_typeCIndexEquiv_of_lt hab, piAlgebraMap_eq_realVec, realVec_sub,
      typeC_signedWeight_eq e he, typeC_signedWeight_eq e he]
  have hge (a b : Fin n) (hab : ¬a < b) (s : Bool) :
      P.root (TauCeti.DynkinType.typeCIndexEquiv n (a, b, s)) =
        (if s then (-1 : ℝ) else 1) • e a +
          (if s then (-1 : ℝ) else 1) • e b := by
    rw [TauCeti.root_rootPairingBaseChange,
      TauCeti.DynkinType.root_typeCIndexEquiv_of_not_lt hab, piAlgebraMap_eq_realVec, realVec_add,
      typeC_signedWeight_eq e he, typeC_signedWeight_eq e he]
  have hdouble (i : Fin n) (s : Bool) :
      (2 * (if s then (-1 : ℝ) else 1)) • e i ∈ range P.root := by
    refine ⟨TauCeti.DynkinType.typeCIndexEquiv n (i, i, s), ?_⟩
    rw [hge i i (lt_irrefl i)]
    module
  have hsum (i j : Fin n) (s : Bool) :
      (if s then (-1 : ℝ) else 1) • e i +
        (if s then (-1 : ℝ) else 1) • e j ∈ range P.root := by
    rcases le_total i j with hij | hji
    · refine ⟨TauCeti.DynkinType.typeCIndexEquiv n (j, i, s), ?_⟩
      rw [hge j i (not_lt.mpr hij), add_comm]
    · exact ⟨TauCeti.DynkinType.typeCIndexEquiv n (i, j, s),
        hge i j (not_lt.mpr hji) s⟩
  have hdiff (i j : Fin n) (hij : i ≠ j) (s : Bool) :
      (if s then (-1 : ℝ) else 1) • e i -
        (if s then (-1 : ℝ) else 1) • e j ∈ range P.root := by
    rcases lt_or_gt_of_ne hij with hltij | hgtij
    · exact ⟨TauCeti.DynkinType.typeCIndexEquiv n (i, j, s), hlt i j hltij s⟩
    · refine ⟨TauCeti.DynkinType.typeCIndexEquiv n (j, i, !s), ?_⟩
      rw [hlt j i hgtij]
      cases s <;> simp <;> module
  refine ⟨e, ?_, ?_⟩
  swap
  · intro i
    change P.root (TauCeti.DynkinType.typeCSimpleIndex n i) = _
    rw [TauCeti.root_rootPairingBaseChange, TauCeti.DynkinType.root_typeCSimpleIndex,
      piAlgebraMap_eq_realVec]
    have hi := i.isLt
    by_cases h : (i : ℕ) + 1 < n
    · have hs := Fin.val_orderSucc_of_lt (i := i) h
      rw [if_pos h, he, he, hs, ← realVec_sub]
      congr 1
      funext k
      have hk := k.isLt
      simp only [Pi.sub_apply, TauCeti.DynkinType.TypeC.weight_apply, CartanMatrix.C,
        Matrix.of_apply, Fin.ext_iff]
      split_ifs <;> omega
    · rw [if_neg h, he, ← realVec_add]
      congr 1
      funext k
      have hk := k.isLt
      simp only [Pi.add_apply, TauCeti.DynkinType.TypeC.weight_apply, CartanMatrix.C,
        Matrix.of_apply, Fin.ext_iff]
      split_ifs <;> omega
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨⟨a, b, s⟩, rfl⟩ := (TauCeti.DynkinType.typeCIndexEquiv n).surjective k
    have hs : (if s then (-1 : ℝ) else 1) = 1 ∨
        (if s then (-1 : ℝ) else 1) = -1 := by cases s <;> simp
    by_cases hab : a < b
    · rw [hlt a b hab s]
      refine Or.inr ⟨a, b, ne_of_lt hab, (if s then (-1 : ℝ) else 1),
        -(if s then (-1 : ℝ) else 1), hs, ?_, ?_⟩
      · rcases hs with hs | hs <;> simp [hs]
      · module
    · rw [hge a b hab s]
      rcases eq_or_ne a b with rfl | hab'
      · exact Or.inl ⟨a, _, hs, by module⟩
      · exact Or.inr ⟨a, b, hab', _, _, hs, hs, rfl⟩
  · rintro (⟨i, ε, hε, rfl⟩ | ⟨i, j, hij, ε, η, hε, hη, rfl⟩)
    · rcases hε with rfl | rfl
      · simpa [P] using hdouble i false
      · simpa [P] using hdouble i true
    · rcases hε with rfl | rfl <;> rcases hη with rfl | rfl
      · simpa [P] using hsum i j false
      · simpa [P, sub_eq_add_neg] using hdiff i j hij false
      · simpa [P, sub_eq_add_neg] using hdiff i j hij true
      · simpa [P] using hsum i j true

/-- The real extension of the integral type-C datum has the standard root set.

Blueprint: root_data.classical_root_datum_coordinates
-/
theorem exists_rootSetC_typeC_coordinateBaseChange (n : ℕ) :
    ∃ e : Basis (Fin n) ℝ (Fin n → ℝ),
      Set.range (TauCeti.rootPairingBaseChange ℝ
        (TauCeti.DynkinType.typeCSimplyConnectedRootDatum n)
        (TauCeti.DynkinType.toLinearMap_typeCSimplyConnectedRootDatum (n := n))).root =
          rootSetC e := by
  obtain ⟨e, he, _⟩ := exists_based_rootSetC_typeC_coordinateBaseChange n
  exact ⟨e, he⟩

end Langlands.RootData
