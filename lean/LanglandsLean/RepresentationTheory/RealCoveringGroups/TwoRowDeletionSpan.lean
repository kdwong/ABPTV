import LanglandsLean.RepresentationTheory.RealCoveringGroups.SubsetPermutation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Maschke

/-! # Two-row polytabloids and subset deletion

Home node: unitary_shimura.two_row_polytabloids.
The auxiliary column functions in TwoRowColumns are deliberately unmarked.
-/

noncomputable section

open Set
open scoped BigOperators InnerProductSpace

namespace Langlands.RealCoveringGroups

variable {ι : Type*}

section

variable [Fintype ι] [DecidableEq ι]

/-- The linear map sending a basis subset to the sum of its subsets of one smaller
cardinality.

Blueprint: unitary_shimura.two_row_polytabloids
-/
def subsetDeletion (k : ℕ) :
    (powersetCard ι (k + 1) → ℂ) →ₗ[ℂ] (powersetCard ι k → ℂ) where
  toFun x T := ∑ S, if T.val ⊆ S.val then x S else 0
  map_add' x y := by
    ext T
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun S _ ↦ by split <;> simp_all)
  map_smul' a x := by
    ext T
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun S _ ↦ by split <;> simp_all)

/-- The coefficient at a subset in the deletion of a basis vector is one precisely
when that subset is contained in the original subset.

Blueprint: unitary_shimura.two_row_polytabloids
-/
theorem subsetDeletion_single (k : ℕ)
    (S : powersetCard ι (k + 1)) (T : powersetCard ι k) :
    subsetDeletion k (Pi.single S 1) T = if T.val ⊆ S.val then 1 else 0 := by
  change (∑ U : powersetCard ι (k + 1), if T.val ⊆ U.val then Pi.single S 1 U else 0) = _
  rw [Finset.sum_eq_single S]
  · simp
  · intro U _ hU
    simp [Ne.symm hU]
  · simp

/-- Deletion commutes with permuting the underlying set.

Blueprint: unitary_shimura.two_row_polytabloids
-/
theorem subsetDeletion_precomp_perm (k : ℕ) (σ : Equiv.Perm ι)
    (x : powersetCard ι (k + 1) → ℂ) :
    subsetDeletion k (fun S ↦ x (powersetCard.map (k + 1) σ.toEmbedding S)) =
      fun T ↦ subsetDeletion k x (powersetCard.map k σ.toEmbedding T) := by
  ext T
  let f (S : powersetCard ι (k + 1)) : ℂ :=
    if (powersetCard.map k σ.toEmbedding T).val ⊆ S.val then x S else 0
  change (∑ S : powersetCard ι (k + 1),
    if T.val ⊆ S.val then x (powersetCard.map (k + 1) σ.toEmbedding S) else 0) = ∑ S, f S
  have h := Equiv.sum_comp (subsetPermutation (k + 1) σ) f
  change (∑ S, f (powersetCard.map (k + 1) σ.toEmbedding S)) = ∑ S, f S at h
  simpa only [f, powersetCard.val_map, Finset.map_subset_map] using h

end

variable {k : ℕ}

def TwoRowColumns.transversal (p : Fin k × Bool ↪ ι) (ε : Fin k → Bool) :
    powersetCard ι k :=
  powersetCard.ofFinEmb k ι
    ⟨fun j ↦ p (j, ε j), fun _ _ h ↦ congrArg Prod.fst (p.injective h)⟩

open TwoRowColumns

theorem TwoRowColumns.mem_transversal (p : Fin k × Bool ↪ ι) (ε : Fin k → Bool) (i : ι) :
    i ∈ (transversal p ε).val ↔ ∃ j, p (j, ε j) = i := by
  simp only [transversal, powersetCard.val_ofFinEmb, Finset.mem_map, Finset.mem_univ, true_and]
  rfl

theorem TwoRowColumns.transversal_injective (p : Fin k × Bool ↪ ι) :
    Function.Injective (transversal p) := by
  intro ε η h
  funext j
  have hj : p (j, ε j) ∈ (transversal p η).val := by
    rw [← h, mem_transversal]
    exact ⟨j, rfl⟩
  obtain ⟨l, hl⟩ := (mem_transversal p η _).mp hj
  have he := p.injective hl
  have hlj : l = j := congrArg Prod.fst he
  subst l
  exact (congrArg Prod.snd he).symm

def TwoRowColumns.columnSign (ε : Fin k → Bool) : ℂ :=
  ∏ j, if ε j then -1 else 1

variable [Fintype ι] [DecidableEq ι]

/-- In the tabloid module of shape $(n-k,k)$, a tabloid is indexed by its second
row. The polytabloid associated to the ordered columns of length two is the
signed sum of their transversals.

Blueprint: unitary_shimura.two_row_polytabloids
-/
def twoRowPolytabloid (p : Fin k × Bool ↪ ι) : powersetCard ι k → ℂ :=
  ∑ ε : Fin k → Bool, columnSign ε • Pi.single (transversal p ε) 1

omit [Fintype ι] in
/-- The polytabloid has coefficient one at the tabloid obtained by taking
the first member of every pair.

Blueprint: unitary_shimura.two_row_polytabloids
-/
theorem twoRowPolytabloid_first_entries (p : Fin k × Bool ↪ ι) :
    twoRowPolytabloid p (powersetCard.ofFinEmb k ι
      ⟨fun j ↦ p (j, false), fun _ _ h ↦ congrArg Prod.fst (p.injective h)⟩) = 1 := by
  let ε₀ : Fin k → Bool := fun _ ↦ false
  change twoRowPolytabloid p (transversal p ε₀) = 1
  rw [twoRowPolytabloid, Finset.sum_apply, Finset.sum_eq_single ε₀]
  · simp [columnSign, ε₀]
  · intro ε _ hε
    have hne := (transversal_injective p).ne hε
    simp [Ne.symm hne]
  · simp

omit [Fintype ι] in
/-- A two-row polytabloid is nonzero.

Blueprint: unitary_shimura.two_row_polytabloids
-/
theorem twoRowPolytabloid_ne_zero (p : Fin k × Bool ↪ ι) : twoRowPolytabloid p ≠ 0 := by
  have hcoord := twoRowPolytabloid_first_entries p
  intro h
  rw [h, Pi.zero_apply] at hcoord
  exact zero_ne_one hcoord

def TwoRowColumns.toggle (j : Fin k) : Equiv.Perm (Fin k → Bool) := by
  let f (ε : Fin k → Bool) (i : Fin k) := if i = j then !(ε i) else ε i
  have hf : Function.Involutive f := by
    intro ε
    funext i
    by_cases h : i = j <;> simp [f, h]
  exact ⟨f, f, hf, hf⟩

theorem TwoRowColumns.columnSign_toggle (j : Fin k) (ε : Fin k → Bool) :
    columnSign (toggle j ε) = -columnSign ε := by
  let f (η : Fin k → Bool) (i : Fin k) : ℂ := if η i then -1 else 1
  change (∏ i, f (toggle j ε) i) = -(∏ i, f ε i)
  rw [Fintype.prod_eq_mul_prod_compl j (f (toggle j ε)),
    Fintype.prod_eq_mul_prod_compl j (f ε)]
  have hprod : (∏ i ∈ {j}ᶜ, f (toggle j ε) i) = ∏ i ∈ {j}ᶜ, f ε i := by
    apply Finset.prod_congr rfl
    intro i hi
    have hne : i ≠ j := by simpa using hi
    simp [f, toggle, hne]
  rw [hprod]
  cases h : ε j <;> simp [f, toggle, h]

/-- Every two-row polytabloid is killed by deletion. For a prescribed
subset of one smaller cardinality, a column disjoint from that subset
pairs the contributing transversals with opposite signs.

Blueprint: unitary_shimura.two_row_polytabloids
-/
theorem subsetDeletion_twoRowPolytabloid (p : Fin (k + 1) × Bool ↪ ι) :
    subsetDeletion k (twoRowPolytabloid p) = 0 := by
  classical
  ext T
  simp only [twoRowPolytabloid, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    subsetDeletion_single, smul_eq_mul, Pi.zero_apply]
  obtain ⟨j, hj₀, hj₁⟩ : ∃ j, p (j, false) ∉ T.val ∧ p (j, true) ∉ T.val := by
    by_contra h
    have hhit (j : Fin (k + 1)) : ∃ b : Bool, p (j, b) ∈ T.val := by
      by_contra! hnone
      exact h ⟨j, hnone false, hnone true⟩
    choose ε hε using hhit
    have hsub : (transversal p ε).val ⊆ T.val := by
      intro i hi
      obtain ⟨j, rfl⟩ := (mem_transversal p ε i).mp hi
      exact hε j
    have hcard := Finset.card_le_card hsub
    rw [powersetCard.card_eq (transversal p ε), powersetCard.card_eq T] at hcard
    omega
  have hsub (ε : Fin (k + 1) → Bool) :
      T.val ⊆ (transversal p (toggle j ε)).val ↔ T.val ⊆ (transversal p ε).val := by
    have hmem (i : ι) (hi : i ∈ T.val) :
        i ∈ (transversal p (toggle j ε)).val ↔ i ∈ (transversal p ε).val := by
      simp only [mem_transversal]
      apply exists_congr
      intro l
      by_cases hl : l = j
      · subst l
        have hbad (b : Bool) : p (j, b) ≠ i := by
          intro he
          cases b
          · apply hj₀
            rwa [he]
          · apply hj₁
            rwa [he]
        simp only [hbad]
      · simp [toggle, hl]
    exact ⟨fun h _ hi ↦ (hmem _ hi).mp (h hi), fun h _ hi ↦ (hmem _ hi).mpr (h hi)⟩
  let f (ε : Fin (k + 1) → Bool) :=
    columnSign ε * (if T.val ⊆ (transversal p ε).val then (1 : ℂ) else 0)
  change ∑ ε, f ε = 0
  have hneg (ε : Fin (k + 1) → Bool) : f (toggle j ε) = -f ε := by
    simp only [f, columnSign_toggle, neg_mul, hsub]
  have h := Equiv.sum_comp (toggle j) f
  simp_rw [hneg, Finset.sum_neg_distrib] at h
  linear_combination -(1 / 2 : ℂ) * h

/-- Add one coordinate outside the prescribed subset. -/
def insertSubset (T : powersetCard ι k) (i : {i // i ∉ T.val}) :
    powersetCard ι (k + 1) :=
  ⟨insert i.val T.val, by
    rw [powersetCard.mem_iff, Finset.card_insert_of_notMem i.property, powersetCard.card_eq T]⟩

omit [Fintype ι] in
private theorem insertSubset_injective (T : powersetCard ι k) :
    Function.Injective (insertSubset T) := by
  intro i j h
  apply Subtype.ext
  have hm : i.val ∈ insert j.val T.val := by
    change i.val ∈ (insertSubset T j).val
    rw [← congrArg Subtype.val h]
    exact Finset.mem_insert_self _ _
  exact (Finset.mem_insert.mp hm).resolve_right i.property

/-- Deletion at a subset sums over the coordinates that can be inserted. -/
theorem subsetDeletion_eq_sum_insert (T : powersetCard ι k)
    (f : powersetCard ι (k + 1) → ℂ) :
    subsetDeletion k f T = ∑ i : {i // i ∉ T.val}, f (insertSubset T i) := by
  let e : {i // i ∉ T.val} ≃ {S : powersetCard ι (k + 1) // T.val ⊆ S.val} :=
    Equiv.ofBijective (fun i ↦ ⟨insertSubset T i, Finset.subset_insert _ _⟩) (by
      constructor
      · intro i j h
        exact insertSubset_injective T (congrArg Subtype.val h)
      · intro S
        obtain ⟨i, hi, he⟩ := Finset.exists_eq_insert_iff.mpr
          ⟨S.property, by rw [powersetCard.card_eq T, powersetCard.card_eq S.val]⟩
        exact ⟨⟨i, hi⟩, Subtype.ext (Subtype.ext he)⟩)
  change (∑ S : powersetCard ι (k + 1), if T.val ⊆ S.val then f S else 0) = _
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  exact (Equiv.sum_comp e (fun S ↦ f S.val)).symm

variable {a b : ι}

private abbrev PairComplement (a b : ι) := {i : ι // i ∉ ({a, b} : Finset ι)}

omit [Fintype ι] in
private theorem pairComplement_ne_left (i : PairComplement a b) : i.val ≠ a := by
  intro h
  exact i.property (by simp [h])

omit [Fintype ι] in
private theorem pairComplement_ne_right (i : PairComplement a b) : i.val ≠ b := by
  intro h
  exact i.property (by simp [h])

private def extendSubset (i : ι) (hi : i = a ∨ i = b)
    (T : powersetCard (PairComplement a b) k) : powersetCard ι (k + 1) :=
  insertSubset (powersetCard.map k (Function.Embedding.subtype _) T)
    ⟨i, Finset.notMem_map_subtype_of_not_property T.val (by
      rcases hi with rfl | rfl <;> simp)⟩

omit [Fintype ι] in
private theorem extendSubset_val (i : ι) (hi : i = a ∨ i = b)
    (T : powersetCard (PairComplement a b) k) :
    (extendSubset i hi T).val = insert i (T.val.map (Function.Embedding.subtype _)) := rfl

omit [Fintype ι] in
private theorem swap_map_extendSubset (T : powersetCard (PairComplement a b) k) :
    powersetCard.map (k + 1) (Equiv.swap a b).toEmbedding
      (extendSubset a (Or.inl rfl) T) = extendSubset b (Or.inr rfl) T := by
  apply Subtype.ext
  rw [powersetCard.val_map, extendSubset_val, extendSubset_val, Finset.map_insert]
  have h : (Function.Embedding.subtype (fun i : ι ↦ i ∉ ({a, b} : Finset ι))).trans
      (Equiv.swap a b).toEmbedding = Function.Embedding.subtype _ := by
    ext i
    exact Equiv.swap_apply_of_ne_of_ne (pairComplement_ne_left i) (pairComplement_ne_right i)
  rw [Finset.map_map, h]
  simp

omit [Fintype ι] in
private theorem swap_fixes_subset_of_mem (S : powersetCard ι k)
    (ha : a ∈ S.val) (hb : b ∈ S.val) :
    powersetCard.map k (Equiv.swap a b).toEmbedding S = S := by
  apply Subtype.ext
  ext i
  rw [powersetCard.val_map, Finset.mem_map_equiv, Equiv.symm_swap]
  by_cases hia : i = a
  · subst i
    simp [ha, hb]
  by_cases hib : i = b
  · subst i
    simp [ha, hb]
  rw [Equiv.swap_apply_of_ne_of_ne hia hib]

private def extendInsertEquiv (hab : a ≠ b) (T : powersetCard (PairComplement a b) k) :
    Option {i : PairComplement a b // i ∉ T.val} ≃
      {i : ι // i ∉ (extendSubset a (Or.inl rfl) T).val} := by
  let e := Function.Embedding.subtype (fun i : ι ↦ i ∉ ({a, b} : Finset ι))
  have hb : b ∉ (extendSubset a (Or.inl rfl) T).val := by
    rw [extendSubset_val]
    simp [hab.symm]
  let f : Option {i : PairComplement a b // i ∉ T.val} →
      {i : ι // i ∉ (extendSubset a (Or.inl rfl) T).val}
    | none => ⟨b, hb⟩
    | some i => ⟨i.val.val, by
      rw [extendSubset_val]
      have hnot : e i.val ∉ T.val.map e := fun h ↦ i.property ((Finset.mem_map' e).mp h)
      exact fun h ↦ (Finset.mem_insert.mp h).elim (pairComplement_ne_left i.val) hnot⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j h
    have h' := congrArg Subtype.val h
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact (pairComplement_ne_right j.val h'.symm).elim
    | some i =>
      cases j with
      | none => exact (pairComplement_ne_right i.val h').elim
      | some j => exact congrArg some (Subtype.ext (Subtype.ext h'))
  · intro i
    by_cases hib : i.val = b
    · exact ⟨none, Subtype.ext hib.symm⟩
    have hi : i.val ∉ insert a (T.val.map e) := i.property
    have hia : i.val ≠ a := fun he ↦ hi (Finset.mem_insert.mpr (Or.inl he))
    let j : PairComplement a b := ⟨i.val, by simp [hia, hib]⟩
    have hj : j ∉ T.val := fun hm ↦ hi
      (Finset.mem_insert.mpr (Or.inr (Finset.mem_map_of_mem e hm)))
    exact ⟨some ⟨j, hj⟩, Subtype.ext rfl⟩

private def pairDifference (f : powersetCard ι (k + 1) → ℂ)
    (T : powersetCard (PairComplement a b) k) : ℂ :=
  f (extendSubset a (Or.inl rfl) T) - f (extendSubset b (Or.inr rfl) T)

private theorem subsetDeletion_pairDifference {f : powersetCard ι (k + 2) → ℂ}
    (hab : a ≠ b) (hf : subsetDeletion (k + 1) f = 0) :
    subsetDeletion k (pairDifference (a := a) (b := b) f) = 0 := by
  let σ := Equiv.swap a b
  let g (S : powersetCard ι (k + 2)) :=
    f S - f (powersetCard.map (k + 2) σ.toEmbedding S)
  have hg : subsetDeletion (k + 1) g = 0 := by
    change subsetDeletion (k + 1) (f - fun S ↦ f
      (powersetCard.map (k + 2) σ.toEmbedding S)) = 0
    rw [map_sub, subsetDeletion_precomp_perm, hf]
    simp
    rfl
  ext T
  rw [subsetDeletion_eq_sum_insert]
  let A := extendSubset a (Or.inl rfl) T
  let e := extendInsertEquiv hab T
  have hsum : (∑ i : {i // i ∉ A.val}, g (insertSubset A i)) = 0 := by
    rw [← subsetDeletion_eq_sum_insert, hg]
    rfl
  have hsum' := (Equiv.sum_comp e (fun i ↦ g (insertSubset A i))).trans hsum
  rw [Fintype.sum_option] at hsum'
  have hnone : g (insertSubset A (e none)) = 0 := by
    have ha : a ∈ (insertSubset A (e none)).val := by
      change a ∈ insert b (insert a _)
      simp
    have hb : b ∈ (insertSubset A (e none)).val := by
      change b ∈ insert b (insert a _)
      simp
    dsimp only [g, σ]
    rw [swap_fixes_subset_of_mem _ ha hb, sub_self]
  have hsome (i : {i : PairComplement a b // i ∉ T.val}) :
      g (insertSubset A (e (some i))) = pairDifference f (insertSubset T i) := by
    have hS : insertSubset A (e (some i)) =
        extendSubset a (Or.inl rfl) (insertSubset T i) := by
      apply Subtype.ext
      let E := Function.Embedding.subtype (fun i : ι ↦ i ∉ ({a, b} : Finset ι))
      change insert i.val.val (insert a (T.val.map E)) =
        insert a ((insert i.val T.val).map E)
      rw [Finset.map_insert, Finset.insert_comm]
      rfl
    rw [hS]
    dsimp only [g, σ, pairDifference]
    rw [swap_map_extendSubset]
  simpa only [hnone, zero_add, hsome, Pi.zero_apply] using hsum'

private def prependColumn (hab : a ≠ b) (p : Fin k × Bool ↪ PairComplement a b) :
    Fin (k + 1) × Bool ↪ ι where
  toFun z := Fin.cases (if z.2 then b else a) (fun j ↦ (p (j, z.2)).val) z.1
  inj' := by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    cases i using Fin.cases <;> cases j using Fin.cases
    · cases s <;> cases t <;> simp_all
    · change (if s then b else a) = (p (_, t)).val at h
      cases s
      · exact (pairComplement_ne_left _ h.symm).elim
      · exact (pairComplement_ne_right _ h.symm).elim
    · change (p (_, s)).val = (if t then b else a) at h
      cases t
      · exact (pairComplement_ne_left _ h).elim
      · exact (pairComplement_ne_right _ h).elim
    · have h' := p.injective (Subtype.ext h)
      exact congrArg (fun z : Fin k × Bool ↦ (z.1.succ, z.2)) h'

omit [Fintype ι] in
private theorem transversal_prependColumn (hab : a ≠ b)
    (p : Fin k × Bool ↪ PairComplement a b) (d : Bool) (ε : Fin k → Bool) :
    transversal (prependColumn hab p) (Fin.cons d ε) =
      extendSubset (if d then b else a) (by cases d <;> simp) (transversal p ε) := by
  apply Subtype.ext
  ext i
  rw [mem_transversal, Fin.exists_fin_succ, extendSubset_val, Finset.mem_insert,
    Finset.mem_map]
  simp only [prependColumn, Fin.cons_zero, Fin.cons_succ,
    mem_transversal, Function.Embedding.subtype_apply]
  constructor
  · rintro (h | ⟨j, hj⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨p (j, ε j), ⟨j, rfl⟩, hj⟩
  · rintro (h | ⟨_, ⟨j, rfl⟩, hj⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨j, hj⟩

private theorem columnSign_cons (d : Bool) (ε : Fin k → Bool) :
    columnSign (Fin.cons d ε) = (if d then -1 else 1) * columnSign ε := by
  simp only [columnSign, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

private def polytabloidPairing (p : Fin k × Bool ↪ ι) (f : powersetCard ι k → ℂ) : ℂ :=
  ∑ ε : Fin k → Bool, columnSign ε * f (transversal p ε)

omit [Fintype ι] in
private theorem polytabloidPairing_pairDifference (hab : a ≠ b)
    (p : Fin k × Bool ↪ PairComplement a b) (f : powersetCard ι (k + 1) → ℂ) :
    polytabloidPairing p (pairDifference f) =
      polytabloidPairing (prependColumn hab p) f := by
  let e := Fin.consEquiv (fun _ : Fin (k + 1) ↦ Bool)
  unfold polytabloidPairing
  have h := Equiv.sum_comp e (fun ε ↦ columnSign ε * f (transversal (prependColumn hab p) ε))
  change (∑ q : Bool × (Fin k → Bool),
    columnSign (Fin.cons q.1 q.2) * f (transversal (prependColumn hab p) (Fin.cons q.1 q.2))) =
    _ at h
  rw [← h, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [columnSign_cons, transversal_prependColumn, Bool.false_eq_true, if_false, if_true,
    one_mul, neg_mul, Finset.sum_neg_distrib, pairDifference, mul_sub,
    Finset.sum_sub_distrib]
  ring

private def IsSubsetHarmonic : (j : ℕ) → (powersetCard ι j → ℂ) → Prop
  | 0, _ => True
  | j + 1, f => subsetDeletion j f = 0

private theorem card_pairComplement (hab : a ≠ b) :
    Fintype.card (PairComplement a b) = Fintype.card ι - 2 := by
  change Fintype.card {i : ι // ¬i ∈ ({a, b} : Finset ι)} = _
  rw [Fintype.card_subtype_compl, Fintype.card_coe,
    Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]

private theorem eq_zero_of_subsetHarmonic_of_polytabloidPairing (j : ℕ) :
    ∀ {I : Type*} [Fintype I] [DecidableEq I], 2 * j ≤ Fintype.card I →
      ∀ f : powersetCard I j → ℂ, IsSubsetHarmonic j f →
        (∀ p : Fin j × Bool ↪ I, polytabloidPairing p f = 0) → f = 0 := by
  induction j with
  | zero =>
    intro I _ _ _ f _ hp
    let p : Fin 0 × Bool ↪ I := ⟨fun x ↦ Fin.elim0 x.1, fun {x} _ ↦ Fin.elim0 x.1⟩
    let ε : Fin 0 → Bool := default
    have h := hp p
    unfold polytabloidPairing at h
    rw [Fintype.sum_unique] at h
    ext T
    have he : transversal p ε = T := by
      apply Subtype.ext
      rw [Finset.card_eq_zero.mp (powersetCard.card_eq (transversal p ε)),
        Finset.card_eq_zero.mp (powersetCard.card_eq T)]
    change columnSign ε * f (transversal p ε) = 0 at h
    simpa [columnSign, he] using h
  | succ j ih =>
    intro I _ _ hcard f hf hp
    change subsetDeletion j f = 0 at hf
    have hdifference (a b : I) (hab : a ≠ b) : pairDifference (a := a) (b := b) f = 0 := by
      have hcard' := card_pairComplement hab
      apply ih (I := PairComplement a b) (by omega)
      · cases j with
        | zero => trivial
        | succ j => exact subsetDeletion_pairDifference hab hf
      · intro p
        rw [polytabloidPairing_pairDifference hab]
        exact hp _
    have hreplace (T : powersetCard I j) (i l : {i // i ∉ T.val}) :
        f (insertSubset T i) = f (insertSubset T l) := by
      by_cases he : i.val = l.val
      · rw [(Subtype.ext he : i = l)]
      let P := fun x : I ↦ x ∉ ({i.val, l.val} : Finset I)
      have hP (x : I) (hx : x ∈ T.val) : P x := by
        simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ i.property (h ▸ hx), fun h ↦ l.property (h ▸ hx)⟩
      have hmap := Finset.subtype_map_of_mem hP
      let U : powersetCard (PairComplement i.val l.val) j :=
        ⟨T.val.subtype P, by rw [powersetCard.mem_iff, ← Finset.card_map
          (f := Function.Embedding.subtype P), hmap, powersetCard.card_eq T]⟩
      have hval (x : I) (hx : x = i.val ∨ x = l.val) (hnot : x ∉ T.val) :
          extendSubset x hx U = insertSubset T ⟨x, hnot⟩ := by
        apply Subtype.ext
        rw [extendSubset_val]
        change insert x ((T.val.subtype P).map (Function.Embedding.subtype P)) =
          insert x T.val
        rw [hmap]
      have h := congrFun (hdifference i.val l.val he) U
      dsimp only [pairDifference, Pi.zero_apply] at h
      rw [hval i.val (Or.inl rfl) i.property, hval l.val (Or.inr rfl) l.property] at h
      exact sub_eq_zero.mp h
    ext S
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [powersetCard.card_eq S]; omega)
    let T : powersetCard I j := ⟨S.val.erase i, by
      rw [powersetCard.mem_iff, Finset.card_erase_of_mem hi, powersetCard.card_eq S]
      omega⟩
    let x : {i // i ∉ T.val} := ⟨i, Finset.notMem_erase _ _⟩
    have hx : insertSubset T x = S := Subtype.ext (Finset.insert_erase hi)
    have hsum : (∑ i : {i // i ∉ T.val}, f (insertSubset T i)) = 0 := by
      rw [← subsetDeletion_eq_sum_insert, hf]
      rfl
    have hconst : (∑ _ : {i // i ∉ T.val}, f S) = 0 := by
      calc
        (∑ _ : {i // i ∉ T.val}, f S) = ∑ i : {i // i ∉ T.val}, f (insertSubset T i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← hx]
          exact hreplace T x i
        _ = 0 := hsum
    let _ : Nonempty {i // i ∉ T.val} := ⟨x⟩
    have hn : (Fintype.card {i // i ∉ T.val} : ℂ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card {i // i ∉ T.val} ≠ 0)
    exact (mul_eq_zero.mp (by simpa [Finset.sum_const, nsmul_eq_mul] using hconst)).resolve_left hn

private theorem columnSign_conj (ε : Fin k → Bool) :
    (starRingEnd ℂ) (columnSign ε) = columnSign ε := by
  rw [columnSign, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases ε i <;> simp

private theorem inner_twoRowPolytabloid (p : Fin k × Bool ↪ ι)
    (x : EuclideanSpace ℂ (powersetCard ι k)) :
    ⟪(EuclideanSpace.equiv (powersetCard ι k) ℂ).symm (twoRowPolytabloid p), x⟫_ℂ =
      polytabloidPairing p (EuclideanSpace.equiv (powersetCard ι k) ℂ x) := by
  rw [twoRowPolytabloid, map_sum, sum_inner, polytabloidPairing]
  apply Finset.sum_congr rfl
  intro ε _
  rw [map_smul, inner_smul_left, columnSign_conj]
  change columnSign ε * ⟪WithLp.toLp 2 (Pi.single (transversal p ε) 1), x⟫_ℂ = _
  rw [PiLp.toLp_single, EuclideanSpace.inner_single_left, map_one, one_mul]
  rfl

/-- The Specht submodule spanned by the two-row polytabloids equals the kernel
of subset deletion when the second row is no longer than the first.

Blueprint: unitary_shimura.two_row_polytabloids
-/
theorem span_twoRowPolytabloids_eq_ker_subsetDeletion (hcard : 2 * (k + 1) ≤ Fintype.card ι) :
    Submodule.span ℂ (Set.range (twoRowPolytabloid (ι := ι) (k := k + 1))) =
      LinearMap.ker (subsetDeletion (ι := ι) k) := by
  let P := Submodule.span ℂ (Set.range (twoRowPolytabloid (ι := ι) (k := k + 1)))
  have hle : P ≤ LinearMap.ker (subsetDeletion k) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    exact subsetDeletion_twoRowPolytabloid p
  refine le_antisymm hle ?_
  intro f hf
  let e := (EuclideanSpace.equiv (powersetCard ι (k + 1)) ℂ).toLinearEquiv
  let Q := P.comap e.toLinearMap
  obtain ⟨y, hy, z, hz, he⟩ := Q.exists_add_mem_mem_orthogonal (e.symm f)
  have hdecomp : f = e y + e z := by simpa using congrArg e he
  have hy' : e y ∈ P := hy
  have hD : subsetDeletion k (e z) = 0 := by
    change subsetDeletion k f = 0 at hf
    have hyD : subsetDeletion k (e y) = 0 := hle hy'
    rwa [hdecomp, map_add, hyD, zero_add] at hf
  have ho (p : Fin (k + 1) × Bool ↪ ι) : polytabloidPairing p (e z) = 0 := by
    change polytabloidPairing p (EuclideanSpace.equiv (powersetCard ι (k + 1)) ℂ z) = 0
    rw [← inner_twoRowPolytabloid]
    apply Submodule.inner_right_of_mem_orthogonal _ hz
    change e (e.symm (twoRowPolytabloid p)) ∈ P
    rw [LinearEquiv.apply_symm_apply]
    exact Submodule.subset_span ⟨p, rfl⟩
  have hzero := eq_zero_of_subsetHarmonic_of_polytabloidPairing (k + 1) hcard (e z) hD ho
  rw [hdecomp, hzero, add_zero]
  exact hy'

end Langlands.RealCoveringGroups
