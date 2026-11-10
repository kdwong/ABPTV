import LanglandsLean.AlgebraicGroups.RootData.CanonicalCoordinateRootForm
import LanglandsLean.AlgebraicGroups.RootData.ClassifiedRootLengths
import LanglandsLean.AlgebraicGroups.RootData.ClassicalRootDatumCoordinates
import LanglandsLean.AlgebraicGroups.RootData.F4RootDatumCoordinates

/-!
# Canonical coordinates from the original Cartan type

Home node: root_data.standard_type_coordinates.
Coordinate recognition and the canonical-form identities are conclusions
on the original weight space. Draft: all verification remains deferred.
-/

noncomputable section

open Module Set
open scoped BigOperators Classical

namespace Langlands.RootData

private theorem image_rootSetB {I V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : Basis I ℝ V) (f : V ≃ₗ[ℝ] W) :
    f '' rootSetB e = rootSetB (e.map f) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases hy with ⟨i, ε, hε, rfl⟩ | ⟨i, j, hij, ε, η, hε, hη, rfl⟩
    · exact Or.inl ⟨i, ε, hε, by simp⟩
    · exact Or.inr ⟨i, j, hij, ε, η, hε, hη, by simp⟩
  · rintro (⟨i, ε, hε, rfl⟩ | ⟨i, j, hij, ε, η, hε, hη, rfl⟩)
    · exact ⟨ε • e i, Or.inl ⟨i, ε, hε, rfl⟩, by simp⟩
    · exact ⟨ε • e i + η • e j, Or.inr ⟨i, j, hij, ε, η, hε, hη, rfl⟩,
        by simp⟩

private theorem image_rootSetC {I V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : Basis I ℝ V) (f : V ≃ₗ[ℝ] W) :
    f '' rootSetC e = rootSetC (e.map f) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases hy with ⟨i, ε, hε, rfl⟩ | ⟨i, j, hij, ε, η, hε, hη, rfl⟩
    · exact Or.inl ⟨i, ε, hε, by simp⟩
    · exact Or.inr ⟨i, j, hij, ε, η, hε, hη, by simp⟩
  · rintro (⟨i, ε, hε, rfl⟩ | ⟨i, j, hij, ε, η, hε, hη, rfl⟩)
    · exact ⟨(2 * ε) • e i, Or.inl ⟨i, ε, hε, rfl⟩, by simp⟩
    · exact ⟨ε • e i + η • e j, Or.inr ⟨i, j, hij, ε, η, hε, hη, rfl⟩,
        by simp⟩

private theorem image_rootSetF4 {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : Basis (Fin 4) ℝ V) (f : V ≃ₗ[ℝ] W) :
    f '' rootSetF4 e = rootSetF4 (e.map f) := by
  unfold rootSetF4
  rw [Set.image_union, image_rootSetB]
  congr 1
  ext x
  constructor
  · rintro ⟨y, ⟨ε, hε, rfl⟩, rfl⟩
    exact ⟨ε, hε, by simp⟩
  · rintro ⟨ε, hε, rfl⟩
    exact ⟨(1 / 2 : ℝ) • ∑ i, ε i • e i, ⟨ε, hε, rfl⟩, by simp⟩

private theorem image_range_root_of_equiv
    {ι κ V N W N' : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup N] [Module ℝ N]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup N'] [Module ℝ N']
    (P : RootPairing ι ℝ V N) (Q : RootPairing κ ℝ W N') (E : P.Equiv Q) :
    (RootPairing.Equiv.weightEquiv P Q E).symm '' range Q.root = range P.root := by
  let f := RootPairing.Equiv.weightEquiv P Q E
  have hr (i : ι) : f.symm (Q.root (E.indexEquiv i)) = P.root i := by
    rw [← RootPairing.Hom.root_weightMap_apply P Q i E.toHom]
    exact f.symm_apply_apply _
  ext x
  constructor
  · rintro ⟨y, ⟨j, rfl⟩, rfl⟩
    exact ⟨E.indexEquiv.symm j, by simpa using (hr (E.indexEquiv.symm j)).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Q.root (E.indexEquiv i), ⟨E.indexEquiv i, rfl⟩, hr i⟩

variable {ι V N : Type*} [Fintype ι]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ V N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
  (Δ : P.Base)

/-- The original Cartan type B supplies the coordinate root set and the
canonical metric identities on the original weight space.

Blueprint: root_data.standard_type_coordinates
-/
theorem exists_canonical_coordinates_of_hasCartanType_B {n : ℕ} (hn : 0 < n)
    (ht : TauCeti.HasCartanType P Δ (.B n)) :
    ∃ (e : Basis (Fin n) ℝ V) (c : ℝ), 0 < c ∧ range P.root = rootSetB e ∧
      ∀ i j, (P.posRootForm ℤ).form (e i) (e j) = if i = j then c else 0 := by
  classical
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let Q := TauCeti.DynkinType.typeBSimplyConnectedRootDatum n
  let hQ := TauCeti.DynkinType.toLinearMap_typeBSimplyConnectedRootDatum (n := n)
  obtain ⟨E⟩ := nonempty_equiv_coordinateBaseChange_of_hasCartanType ℝ Q hQ
    (TauCeti.DynkinType.typeBSimplyConnectedBase n) P Δ (.B n) ht
    (TauCeti.DynkinType.hasCartanType_typeBSimplyConnectedRootDatum n)
    (by simp [TauCeti.DynkinType.rank])
    (TauCeti.DynkinType.abs_pairing_typeBSimplyConnectedRootDatum_le_two)
  obtain ⟨e, he⟩ := exists_rootSetB_typeB_coordinateBaseChange n
  let f := (RootPairing.Equiv.weightEquiv P
    (TauCeti.rootPairingBaseChange ℝ Q hQ) E).symm
  have hroots : range P.root = rootSetB (e.map f) := by
    rw [← image_rootSetB e f, ← he]
    exact (image_range_root_of_equiv P _ E).symm
  obtain ⟨c, hc, hform⟩ :=
    exists_canonical_equal_orthogonal_coordinates_of_rootSetB P (e.map f) hroots
  refine ⟨e.map f, c, hc, hroots, ?_⟩
  intro i j
  by_cases hij : i = j
  · simpa only [if_pos hij] using hform i j
  · simpa only [if_neg hij] using hform i j

/-- The original Cartan type C supplies the usual coordinate root set
and its canonical orthogonal metric.

Blueprint: root_data.standard_type_coordinates
-/
theorem exists_canonical_coordinates_of_hasCartanType_C {n : ℕ} (hn : 0 < n)
    (ht : TauCeti.HasCartanType P Δ (.C n)) :
    ∃ (e : Basis (Fin n) ℝ V) (c : ℝ), 0 < c ∧ range P.root = rootSetC e ∧
      ∀ i j, (P.posRootForm ℤ).form (e i) (e j) = if i = j then c else 0 := by
  classical
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let Q := TauCeti.DynkinType.typeCSimplyConnectedRootDatum n
  let hQ := TauCeti.DynkinType.toLinearMap_typeCSimplyConnectedRootDatum (n := n)
  obtain ⟨E⟩ := nonempty_equiv_coordinateBaseChange_of_hasCartanType ℝ Q hQ
    (TauCeti.DynkinType.typeCSimplyConnectedBase n) P Δ (.C n) ht
    (TauCeti.DynkinType.hasCartanType_typeCSimplyConnectedRootDatum n)
    (by simp [TauCeti.DynkinType.rank])
    (TauCeti.DynkinType.abs_pairing_typeCSimplyConnectedRootDatum_le_two)
  obtain ⟨e, he⟩ := exists_rootSetC_typeC_coordinateBaseChange n
  let f := (RootPairing.Equiv.weightEquiv P
    (TauCeti.rootPairingBaseChange ℝ Q hQ) E).symm
  have hroots : range P.root = rootSetC (e.map f) := by
    rw [← image_rootSetC e f, ← he]
    exact (image_range_root_of_equiv P _ E).symm
  obtain ⟨c, hc, hform⟩ :=
    exists_canonical_equal_orthogonal_coordinates_of_rootSetC P (e.map f) hroots
  refine ⟨e.map f, c, hc, hroots, ?_⟩
  intro i j
  by_cases hij : i = j
  · simpa only [if_pos hij] using hform i j
  · simpa only [if_neg hij] using hform i j

/-- The original Cartan type F4 supplies the four coordinate vectors,
the complete root set, and the original canonical-form identities.

Blueprint: root_data.standard_type_coordinates
-/
theorem exists_canonical_coordinates_of_hasCartanType_F4
    (ht : TauCeti.HasCartanType P Δ .F4) :
    ∃ (e : Basis (Fin 4) ℝ V) (c : ℝ), 0 < c ∧ range P.root = rootSetF4 e ∧
      ∀ i j, (P.posRootForm ℤ).form (e i) (e j) = if i = j then c else 0 := by
  classical
  let Q := TauCeti.DynkinType.f4SimplyConnectedRootDatum
  let hQ := TauCeti.DynkinType.f4SimplyConnectedRootDatum_toLinearMap_apply_apply
  obtain ⟨E⟩ := nonempty_equiv_coordinateBaseChange_of_hasCartanType ℝ Q hQ
    TauCeti.DynkinType.f4SimplyConnectedBase P Δ .F4 ht
    TauCeti.DynkinType.hasCartanType_f4SimplyConnectedRootDatum
    (by simp [TauCeti.DynkinType.rank])
    TauCeti.DynkinType.abs_pairing_f4SimplyConnectedRootDatum_le_two
  obtain ⟨e, he⟩ := exists_rootSetF4_f4_coordinateBaseChange
  let f := (RootPairing.Equiv.weightEquiv P
    (TauCeti.rootPairingBaseChange ℝ Q hQ) E).symm
  have hroots : range P.root = rootSetF4 (e.map f) := by
    rw [← image_rootSetF4 e f, ← he]
    exact (image_range_root_of_equiv P _ E).symm
  obtain ⟨c, hc, hform⟩ :=
    exists_canonical_equal_orthogonal_coordinates_of_rootSetF4 P (e.map f) hroots
  exact ⟨e.map f, c, hc, hroots, hform⟩

private theorem rootSetB_reindex {I J : Type*} (e : Basis I ℝ V) (q : I ≃ J) :
    rootSetB (e.reindex q) = rootSetB e := by
  ext x
  constructor
  · rintro (⟨i, ε, hε, rfl⟩ | ⟨i, j, hij, ε, η, hε, hη, rfl⟩)
    · exact Or.inl ⟨q.symm i, ε, hε, by simp only [Basis.reindex_apply]⟩
    · exact Or.inr ⟨q.symm i, q.symm j, q.symm.injective.ne hij,
        ε, η, hε, hη, by simp only [Basis.reindex_apply]⟩
  · rintro (⟨i, ε, hε, rfl⟩ | ⟨i, j, hij, ε, η, hε, hη, rfl⟩)
    · exact Or.inl ⟨q i, ε, hε, by simp⟩
    · exact Or.inr ⟨q i, q j, q.injective.ne hij, ε, η, hε, hη, by simp⟩

/-- Even type-B rank yields the actual pair-indexed coordinate basis
required for the all-long strongly orthogonal family.

Blueprint: root_data.standard_type_coordinates
-/
theorem exists_canonical_coordinates_of_hasCartanType_B_even {m : ℕ} (hm : 0 < m)
    (ht : TauCeti.HasCartanType P Δ (.B (2 * m))) :
    ∃ (e : Basis (Fin m × Fin 2) ℝ V) (c : ℝ),
      0 < c ∧ range P.root = rootSetB e ∧
        ∀ i j, (P.posRootForm ℤ).form (e i) (e j) = if i = j then c else 0 := by
  obtain ⟨e, c, hc, hroots, hform⟩ :=
    exists_canonical_coordinates_of_hasCartanType_B P Δ (by omega) ht
  let q : Fin (2 * m) ≃ (Fin m × Fin 2) :=
    Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  refine ⟨e.reindex q, c, hc, ?_, ?_⟩
  · simpa only [rootSetB_reindex] using hroots
  · intro i j
    simpa only [Basis.reindex_apply, q.symm.injective.eq_iff] using
      hform (q.symm i) (q.symm j)

/-- Odd type-B rank yields the pair-indexed basis together with its
single remaining axis, without a coordinate assumption.

Blueprint: root_data.standard_type_coordinates
-/
theorem exists_canonical_coordinates_of_hasCartanType_B_odd {m : ℕ} (hm : 0 < m)
    (ht : TauCeti.HasCartanType P Δ (.B (2 * m + 1))) :
    ∃ (e : Basis ((Fin m × Fin 2) ⊕ Unit) ℝ V) (c : ℝ),
      0 < c ∧ range P.root = rootSetB e ∧
        ∀ i j, (P.posRootForm ℤ).form (e i) (e j) = if i = j then c else 0 := by
  obtain ⟨e, c, hc, hroots, hform⟩ :=
    exists_canonical_coordinates_of_hasCartanType_B P Δ (by omega) ht
  let q : Fin (2 * m + 1) ≃ ((Fin m × Fin 2) ⊕ Unit) :=
    Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  refine ⟨e.reindex q, c, hc, ?_, ?_⟩
  · simpa only [rootSetB_reindex] using hroots
  · intro i j
    simpa only [Basis.reindex_apply, q.symm.injective.eq_iff] using
      hform (q.symm i) (q.symm j)

/-- The existing classification supplies every coordinate and length
case required by the original componentwise conjugacy argument.

Blueprint: root_data.standard_type_coordinates
-/
theorem classified_component_root_geometry [Nonempty ι] [P.IsIrreducible] :
    (∃ t : TauCeti.DynkinType, t.Valid ∧ t.IsSimplyLaced ∧
      TauCeti.HasCartanType P Δ t ∧
        ∀ i j, (P.posRootForm ℤ).rootLength j ≤ (P.posRootForm ℤ).rootLength i) ∨
    (∃ m : ℕ, 0 < m ∧ TauCeti.HasCartanType P Δ (.B (2 * m)) ∧
      ∃ (e : Basis (Fin m × Fin 2) ℝ V) (c : ℝ), 0 < c ∧
        range P.root = rootSetB e ∧
          ∀ i j, (P.posRootForm ℤ).form (e i) (e j) = if i = j then c else 0) ∨
    (∃ m : ℕ, 0 < m ∧ TauCeti.HasCartanType P Δ (.B (2 * m + 1)) ∧
      ∃ (e : Basis ((Fin m × Fin 2) ⊕ Unit) ℝ V) (c : ℝ), 0 < c ∧
        range P.root = rootSetB e ∧
          ∀ i j, (P.posRootForm ℤ).form (e i) (e j) = if i = j then c else 0) ∨
    (∃ n : ℕ, 3 ≤ n ∧ TauCeti.HasCartanType P Δ (.C n) ∧
      ∃ (e : Basis (Fin n) ℝ V) (c : ℝ), 0 < c ∧
        range P.root = rootSetC e ∧
          ∀ i j, (P.posRootForm ℤ).form (e i) (e j) = if i = j then c else 0) ∨
    (TauCeti.HasCartanType P Δ .F4 ∧
      ∃ (e : Basis (Fin 4) ℝ V) (c : ℝ), 0 < c ∧
        range P.root = rootSetF4 e ∧
          ∀ i j, (P.posRootForm ℤ).form (e i) (e j) = if i = j then c else 0) ∨
    (TauCeti.HasCartanType P Δ .G2 ∧ P.IsG2) := by
  obtain ⟨t, ⟨hv, ht⟩, _⟩ := TauCeti.existsUnique_dynkinType Δ
  cases t with
  | A n =>
      exact Or.inl ⟨.A n, hv, by trivial, ht,
        maximal_rootLength_of_hasCartanType_isSimplyLaced P Δ ht
          (by trivial) (P.posRootForm ℤ)⟩
  | D n =>
      exact Or.inl ⟨.D n, hv, by trivial, ht,
        maximal_rootLength_of_hasCartanType_isSimplyLaced P Δ ht
          (by trivial) (P.posRootForm ℤ)⟩
  | E6 =>
      exact Or.inl ⟨.E6, hv, by trivial, ht,
        maximal_rootLength_of_hasCartanType_isSimplyLaced P Δ ht
          (by trivial) (P.posRootForm ℤ)⟩
  | E7 =>
      exact Or.inl ⟨.E7, hv, by trivial, ht,
        maximal_rootLength_of_hasCartanType_isSimplyLaced P Δ ht
          (by trivial) (P.posRootForm ℤ)⟩
  | E8 =>
      exact Or.inl ⟨.E8, hv, by trivial, ht,
        maximal_rootLength_of_hasCartanType_isSimplyLaced P Δ ht
          (by trivial) (P.posRootForm ℤ)⟩
  | B n =>
      have hn : 2 ≤ n := by simpa using hv
      let m := n / 2
      by_cases hp : n % 2 = 0
      · have hmn : 2 * m = n := by dsimp [m]; omega
        have hm : 0 < m := by omega
        have ht' : TauCeti.HasCartanType P Δ (.B (2 * m)) := by
          simpa only [hmn] using ht
        exact Or.inr (Or.inl ⟨m, hm, ht',
          exists_canonical_coordinates_of_hasCartanType_B_even P Δ hm ht'⟩)
      · have hmod : n % 2 < 2 := Nat.mod_lt n (by omega)
        have hmn : 2 * m + 1 = n := by dsimp [m]; omega
        have hm : 0 < m := by omega
        have ht' : TauCeti.HasCartanType P Δ (.B (2 * m + 1)) := by
          simpa only [hmn] using ht
        exact Or.inr (Or.inr (Or.inl ⟨m, hm, ht',
          exists_canonical_coordinates_of_hasCartanType_B_odd P Δ hm ht'⟩))
  | C n =>
      have hn : 3 ≤ n := by simpa using hv
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, hn, ht,
        exists_canonical_coordinates_of_hasCartanType_C P Δ (by omega) ht⟩)))
  | F4 =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht,
        exists_canonical_coordinates_of_hasCartanType_F4 P Δ ht⟩))))
  | G2 =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨ht, (hasCartanType_G2_iff P Δ).mp ht⟩))))

end Langlands.RootData
