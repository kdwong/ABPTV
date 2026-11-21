import LanglandsLean.RepresentationTheory.RealCoveringGroups.SubsetPermutation
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Set.PowersetCard
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.LinearCombination
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Maschke

/-! # Two-row polytabloids and subset deletion

The home node is unitary_shimura.two_row_polytabloids.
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

private def transversal (p : Fin k × Bool ↪ ι) (ε : Fin k → Bool) :
    powersetCard ι k :=
  powersetCard.ofFinEmb k ι
    ⟨fun j ↦ p (j, ε j), fun _ _ h ↦ congrArg Prod.fst (p.injective h)⟩

private theorem mem_transversal (p : Fin k × Bool ↪ ι) (ε : Fin k → Bool) (i : ι) :
    i ∈ (transversal p ε).val ↔ ∃ j, p (j, ε j) = i := by
  simp only [transversal, powersetCard.val_ofFinEmb, Finset.mem_map, Finset.mem_univ, true_and]
  rfl

private theorem transversal_injective (p : Fin k × Bool ↪ ι) :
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

private def columnSign (ε : Fin k → Bool) : ℂ :=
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

private def toggle (j : Fin k) : Equiv.Perm (Fin k → Bool) := by
  let f (ε : Fin k → Bool) (i : Fin k) := if i = j then !(ε i) else ε i
  have hf : Function.Involutive f := by
    intro ε
    funext i
    by_cases h : i = j <;> simp [f, h]
  exact ⟨f, f, hf, hf⟩

private theorem columnSign_toggle (j : Fin k) (ε : Fin k → Bool) :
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

/-- The symmetric group acts on subset coefficients by substitution of the
inverse permutation.

Blueprint: unitary_shimura.two_row_polytabloids
-/
def unsignedSubsetRepresentation (j : ℕ) :
    Representation ℂ (Equiv.Perm ι) (powersetCard ι j → ℂ) where
  toFun σ :=
    { toFun := fun f S ↦ f (powersetCard.map j σ.symm.toEmbedding S)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    funext S
    change f _ = f S
    congr 1
    apply Subtype.ext
    exact Finset.map_refl
  map_mul' σ τ := by
    apply LinearMap.ext
    intro f
    funext S
    change f _ = f _
    congr 1
    apply Subtype.ext
    simp only [powersetCard.val_map, Finset.map_map]
    rfl

/-- The kernel of deletion, with its symmetric-group action.

Blueprint: unitary_shimura.two_row_polytabloids
-/
def twoRowDeletionKernel (j : ℕ) :
    Subrepresentation (unsignedSubsetRepresentation (ι := ι) (j + 1)) where
  toSubmodule := LinearMap.ker (subsetDeletion j)
  apply_mem_toSubmodule σ := by
    intro f hf
    change subsetDeletion j f = 0 at hf
    change subsetDeletion j (fun S ↦ f (powersetCard.map (j + 1) σ.symm.toEmbedding S)) = 0
    rw [subsetDeletion_precomp_perm, hf]
    rfl

omit [Fintype ι] in
private theorem unsignedSubsetRepresentation_single (σ : Equiv.Perm ι)
    (S : powersetCard ι k) :
    unsignedSubsetRepresentation k σ (Pi.single S 1) =
      Pi.single (powersetCard.map k σ.toEmbedding S) 1 := by
  funext T
  let e := subsetPermutation k σ
  change (Pi.single S (1 : ℂ) : powersetCard ι k → ℂ) (e.symm T) =
    (Pi.single (e S) (1 : ℂ) : powersetCard ι k → ℂ) T
  by_cases h : T = e S
  · subst T
    simp
  · have hn : e.symm T ≠ S := fun he ↦ h (e.symm_apply_eq.mp he)
    simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hn]

private def columnTransposition (p : Fin k × Bool ↪ ι) (j : Fin k) : Equiv.Perm ι :=
  Equiv.swap (p (j, false)) (p (j, true))

omit [Fintype ι] in
private theorem columnTransposition_apply (p : Fin k × Bool ↪ ι)
    (j : Fin k) (ε : Fin k → Bool) (i : Fin k) :
    columnTransposition p j (p (i, ε i)) = p (i, toggle j ε i) := by
  by_cases h : i = j
  · subst i
    cases he : ε j <;> simp [columnTransposition, toggle, he]
  · have hne (b : Bool) : p (i, ε i) ≠ p (j, b) := fun he ↦
      h (congrArg Prod.fst (p.injective he))
    simp [columnTransposition, Equiv.swap_apply_of_ne_of_ne (hne false) (hne true), toggle, h]

omit [Fintype ι] in
private theorem columnTransposition_map_transversal (p : Fin k × Bool ↪ ι)
    (j : Fin k) (ε : Fin k → Bool) :
    powersetCard.map k (columnTransposition p j).toEmbedding (transversal p ε) =
      transversal p (toggle j ε) := by
  apply Subtype.ext
  ext x
  simp only [powersetCard.val_map, Finset.mem_map_equiv, mem_transversal,
    Equiv.eq_symm_apply, columnTransposition_apply]

omit [Fintype ι] in
private theorem unsignedSubsetRepresentation_columnTransposition_polytabloid
    (p : Fin k × Bool ↪ ι) (j : Fin k) :
    unsignedSubsetRepresentation k (columnTransposition p j) (twoRowPolytabloid p) =
      -twoRowPolytabloid p := by
  rw [twoRowPolytabloid, map_sum, ← Finset.sum_neg_distrib]
  simp only [map_smul, unsignedSubsetRepresentation_single, columnTransposition_map_transversal]
  have h := Equiv.sum_comp (toggle j) (fun ε : Fin k → Bool ↦
    -(columnSign ε • (Pi.single (transversal p ε) 1 : powersetCard ι k → ℂ)))
  simpa only [Function.comp_def, columnSign_toggle, neg_smul, neg_neg] using h

omit [Fintype ι] in
/-- A transposition of two coordinates outside a two-row polytabloid's
columns fixes the polytabloid. -/
theorem unsignedSubsetRepresentation_swap_polytabloid_of_disjoint
    (p : Fin k × Bool ↪ ι) (a b : ι)
    (ha : ∀ j, p j ≠ a) (hb : ∀ j, p j ≠ b) :
    unsignedSubsetRepresentation k (Equiv.swap a b) (twoRowPolytabloid p) =
      twoRowPolytabloid p := by
  rw [twoRowPolytabloid, map_sum]
  apply Finset.sum_congr rfl
  intro ε _
  rw [map_smul, unsignedSubsetRepresentation_single]
  congr 2
  apply Subtype.ext
  change (transversal p ε).val.map (Equiv.swap a b).toEmbedding = (transversal p ε).val
  simp only [transversal, powersetCard.val_ofFinEmb, Finset.map_map]
  congr 1
  ext j
  exact Equiv.swap_apply_of_ne_of_ne (ha (j, ε j)) (hb (j, ε j))

/-- The polytabloid of the first $k+1$ disjoint pairs affords the negative
eigenvalue on their transpositions and the positive eigenvalue on all
remaining pair transpositions. -/
theorem exists_twoRowDeletionKernel_pair_eigenvector {r : ℕ}
    (p : Fin r × Bool ↪ ι) (hk : k + 1 ≤ r) :
    ∃ v : (twoRowDeletionKernel (ι := ι) k).toSubmodule, v ≠ 0 ∧ ∀ j : Fin r,
      (twoRowDeletionKernel (ι := ι) k).toRepresentation
        (Equiv.swap (p (j, false)) (p (j, true))) v =
          (if j.val < k + 1 then (-1 : ℂ) else 1) • v := by
  classical
  let q : Fin (k + 1) × Bool ↪ ι :=
    ⟨fun j ↦ p (Fin.castLE hk j.1, j.2), fun x y h ↦ by
      have he := p.injective h
      exact Prod.ext (Fin.ext (congrArg (fun u : Fin r × Bool ↦ u.1.val) he))
        (congrArg (fun u : Fin r × Bool ↦ u.2) he)⟩
  let v : (twoRowDeletionKernel (ι := ι) k).toSubmodule :=
    ⟨twoRowPolytabloid q, LinearMap.mem_ker.mpr (subsetDeletion_twoRowPolytabloid q)⟩
  refine ⟨v, fun h ↦ twoRowPolytabloid_ne_zero q (congrArg Subtype.val h), fun j ↦ ?_⟩
  apply Subtype.ext
  change unsignedSubsetRepresentation (k + 1) (Equiv.swap (p (j, false)) (p (j, true)))
    (twoRowPolytabloid q) = (if j.val < k + 1 then (-1 : ℂ) else 1) • twoRowPolytabloid q
  split_ifs with hj
  · let i : Fin (k + 1) := ⟨j.val, hj⟩
    have he : Fin.castLE hk i = j := Fin.ext rfl
    have hq : columnTransposition q i = Equiv.swap (p (j, false)) (p (j, true)) := by
      change Equiv.swap (p (Fin.castLE hk i, false)) (p (Fin.castLE hk i, true)) = _
      rw [he]
    rw [← hq, unsignedSubsetRepresentation_columnTransposition_polytabloid, neg_one_smul]
  · rw [one_smul]
    apply unsignedSubsetRepresentation_swap_polytabloid_of_disjoint
    all_goals
      intro i he
      have hval := congrArg (fun u : Fin r × Bool ↦ u.1.val) (p.injective he)
      exact hj (hval ▸ i.1.isLt)

omit [Fintype ι] in
/-- At most $k$ disjoint transpositions can move a $k$-element subset. -/
theorem card_filter_swap_moves_subset_le {r : ℕ} (p : Fin r × Bool ↪ ι)
    (S : powersetCard ι k) :
    (Finset.univ.filter fun j : Fin r ↦ powersetCard.map k
      (Equiv.swap (p (j, false)) (p (j, true))).toEmbedding S ≠ S).card ≤ k := by
  classical
  let J := Finset.univ.filter fun j : Fin r ↦ powersetCard.map k
    (Equiv.swap (p (j, false)) (p (j, true))).toEmbedding S ≠ S
  have hmem (j : J) : ∃ b : Bool, p (j.val, b) ∈ S.val := by
    have hj := (Finset.mem_filter.mp j.property).2
    by_contra! h
    apply hj
    apply Subtype.ext
    ext x
    rw [powersetCard.val_map, Finset.mem_map_equiv, Equiv.symm_swap]
    by_cases h₀ : x = p (j.val, false)
    · subst x
      rw [Equiv.swap_apply_left]
      exact iff_of_false (h true) (h false)
    by_cases h₁ : x = p (j.val, true)
    · subst x
      rw [Equiv.swap_apply_right]
      exact iff_of_false (h false) (h true)
    rw [Equiv.swap_apply_of_ne_of_ne h₀ h₁]
  choose b hb using hmem
  let f : J → S.val := fun j ↦ ⟨p (j.val, b j), hb j⟩
  have hf : Function.Injective f := fun i j h ↦
    Subtype.ext (congrArg Prod.fst (p.injective (congrArg Subtype.val h)))
  have hcard := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, powersetCard.card_eq, J] using hcard

set_option backward.isDefEq.respectTransparency false in
/-- If a subgroup contains all transpositions outside a set of fewer
than (k+1) elements, its fixed subspace in the degree (k+1)
deletion kernel is zero.

Blueprint: unitary_shimura.two_row_polytabloids
-/
theorem eq_zero_of_twoRowDeletionInvariant_of_card_lt
    (A : Finset ι) (hA : A.card < k + 1) (hcard : 2 * (k + 1) ≤ Fintype.card ι)
    (G : Subgroup (Equiv.Perm ι)) (hG : ∀ a b : ι, a ∉ A → b ∉ A → Equiv.swap a b ∈ G)
    (f : powersetCard ι (k + 1) → ℂ) (hf : f ∈ LinearMap.ker (subsetDeletion k))
    (hfix : ∀ g : G, unsignedSubsetRepresentation (k + 1) g.val f = f) : f = 0 := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Invertible (Fintype.card G : ℂ) := invertibleOfNonzero (by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0))
  let ρ : Representation ℂ G (powersetCard ι (k + 1) → ℂ) :=
    (unsignedSubsetRepresentation (ι := ι) (k + 1)).comp G.subtype
  let L := Representation.averageMap ρ
  have hright (g : G) (v : powersetCard ι (k + 1) → ℂ) : L (ρ g v) = L v := by
    change ρ.asAlgebraHom (GroupAlgebra.average ℂ G) (ρ g v) = _
    rw [← Representation.asAlgebraHom_single_one, ← Module.End.mul_apply, ← map_mul,
      GroupAlgebra.mul_average_right]
    rfl
  have hkill (p : Fin (k + 1) × Bool ↪ ι) : L (twoRowPolytabloid p) = 0 := by
    obtain ⟨i, h₀, h₁⟩ : ∃ i, p (i, false) ∉ A ∧ p (i, true) ∉ A := by
      by_contra h
      have hsel (i : Fin (k + 1)) : ∃ b, p (i, b) ∈ A := by
        by_cases hm : p (i, false) ∈ A
        · exact ⟨false, hm⟩
        · exact ⟨true, by
            by_contra ht
            exact h ⟨i, hm, ht⟩⟩
      choose b hb using hsel
      let e (i : Fin (k + 1)) : ↥A := ⟨p (i, b i), hb i⟩
      have he : Function.Injective e := fun i j hij ↦
        congrArg Prod.fst (p.injective (congrArg Subtype.val hij))
      have hn := Fintype.card_le_of_injective e he
      exact (not_le_of_gt hA) (by simpa using hn)
    let g : G := ⟨columnTransposition p i, hG _ _ h₀ h₁⟩
    have hg : ρ g (twoRowPolytabloid p) = -twoRowPolytabloid p :=
      unsignedSubsetRepresentation_columnTransposition_polytabloid p i
    have h := hright g (twoRowPolytabloid p)
    rw [hg, map_neg] at h
    funext S
    have he := congrFun h S
    change -(L (twoRowPolytabloid p) S) = L (twoRowPolytabloid p) S at he
    change L (twoRowPolytabloid p) S = 0
    linear_combination -(1 / 2 : ℂ) * he
  have hs : Submodule.span ℂ (range (twoRowPolytabloid (ι := ι) (k := k + 1))) ≤
      LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro v ⟨p, hp⟩
    exact LinearMap.mem_ker.mpr ((congrArg L hp).symm.trans (hkill p))
  rw [span_twoRowPolytabloids_eq_ker_subsetDeletion hcard] at hs
  exact (Representation.averageMap_id ρ f hfix).symm.trans (LinearMap.mem_ker.mp (hs hf))


omit [Fintype ι] in
private theorem eq_smul_polytabloid_of_columnTranspositions (p : Fin k × Bool ↪ ι)
    (f : powersetCard ι k → ℂ)
    (hf : ∀ j, unsignedSubsetRepresentation k (columnTransposition p j) f = -f) :
    f = f (transversal p (fun _ ↦ false)) • twoRowPolytabloid p := by
  classical
  let S₀ := transversal p (fun _ ↦ false)
  have htoggle (j : Fin k) (ε : Fin k → Bool) :
      f (transversal p (toggle j ε)) = -f (transversal p ε) := by
    have h := congrFun (hf j) (transversal p ε)
    change f (powersetCard.map k (columnTransposition p j).symm.toEmbedding
      (transversal p ε)) = _ at h
    rw [show (columnTransposition p j).symm = columnTransposition p j from Equiv.symm_swap _ _,
      columnTransposition_map_transversal] at h
    exact h
  have htrans (ε : Fin k → Bool) : f (transversal p ε) = columnSign ε * f S₀ := by
    let χ (A : Finset (Fin k)) (j : Fin k) := decide (j ∈ A)
    have hχ (A : Finset (Fin k)) : f (transversal p (χ A)) = columnSign (χ A) * f S₀ := by
      induction A using Finset.induction_on with
      | empty => simp [χ, columnSign, S₀]
      | insert j A hj ih =>
        have he : χ (insert j A) = toggle j (χ A) := by
          funext i
          by_cases hi : i = j
          · subst i
            simp [χ, toggle, hj]
          · simp [χ, toggle, hi]
        rw [he, htoggle, columnSign_toggle, ih, neg_mul]
    have he : χ (Finset.univ.filter fun i ↦ ε i) = ε := by
      funext i
      cases h : ε i <;> simp [χ, h]
    rw [← he]
    exact hχ _
  funext S
  change f S = f S₀ * twoRowPolytabloid p S
  by_cases hex : ∃ ε, transversal p ε = S
  · obtain ⟨ε, rfl⟩ := hex
    rw [htrans, twoRowPolytabloid, Finset.sum_apply, Finset.sum_eq_single ε]
    · simp [mul_comm]
    · intro η _ hη
      simp [Ne.symm ((transversal_injective p).ne hη)]
    · simp
  · have hmiss : ∃ j, p (j, false) ∉ S.val ∧ p (j, true) ∉ S.val := by
      by_contra h
      have hhit (j : Fin k) : ∃ e : Bool, p (j, e) ∈ S.val := by
        by_contra! hnone
        exact h ⟨j, hnone false, hnone true⟩
      choose ε hε using hhit
      have hsub : (transversal p ε).val ⊆ S.val := by
        intro i hi
        obtain ⟨j, rfl⟩ := (mem_transversal p ε i).mp hi
        exact hε j
      exact hex ⟨ε, Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by
        rw [powersetCard.card_eq, powersetCard.card_eq]))⟩
    obtain ⟨j, hj₀, hj₁⟩ := hmiss
    have hfix : powersetCard.map k (columnTransposition p j).symm.toEmbedding S = S := by
      apply Subtype.ext
      ext i
      simp only [powersetCard.val_map, Finset.mem_map_equiv, Equiv.symm_symm]
      by_cases h₀ : i = p (j, false)
      · subst i
        simp [columnTransposition, hj₀, hj₁]
      by_cases h₁ : i = p (j, true)
      · subst i
        simp [columnTransposition, hj₀, hj₁]
      simp [columnTransposition, Equiv.swap_apply_of_ne_of_ne h₀ h₁]
    have hv := congrFun (hf j) S
    change f (powersetCard.map k (columnTransposition p j).symm.toEmbedding S) = -f S at hv
    rw [hfix] at hv
    have hzero : f S = 0 := by linear_combination (1 / 2 : ℂ) * hv
    have hpoly : twoRowPolytabloid p S = 0 := by
      rw [twoRowPolytabloid, Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro ε _
      simp [Pi.single_eq_of_ne (fun he ↦ hex ⟨ε, he.symm⟩)]
    simp [hzero, hpoly]


omit [Fintype ι] in
private theorem unsignedSubsetRepresentation_polytabloid_of_extends
    (p q : Fin k × Bool ↪ ι) (σ : Equiv.Perm ι) (hσ : ∀ x, σ (p x) = q x) :
    unsignedSubsetRepresentation k σ (twoRowPolytabloid p) = twoRowPolytabloid q := by
  have hmap (ε : Fin k → Bool) :
      powersetCard.map k σ.toEmbedding (transversal p ε) = transversal q ε := by
    apply Subtype.ext
    ext x
    simp only [powersetCard.val_map, Finset.mem_map_equiv, mem_transversal, Equiv.eq_symm_apply, hσ]
  simp only [twoRowPolytabloid, map_sum, map_smul, unsignedSubsetRepresentation_single, hmap]

/-- The two-row Specht module, realized as the deletion kernel, is irreducible
when the second row is no longer than the first.

Blueprint: unitary_shimura.two_row_polytabloids
-/
theorem twoRowDeletionKernel_irreducible (hcard : 2 * (k + 1) ≤ Fintype.card ι) :
    Representation.IsIrreducible (twoRowDeletionKernel (ι := ι) k).toRepresentation := by
  classical
  obtain ⟨p⟩ : Nonempty (Fin (k + 1) × Bool ↪ ι) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Nat.mul_comm] using hcard)
  let S := (twoRowDeletionKernel (ι := ι) k).toSubmodule
  let ρ := (twoRowDeletionKernel (ι := ι) k).toRepresentation
  change IsSimpleOrder (Subrepresentation ρ)
  let w (q : Fin (k + 1) × Bool ↪ ι) : S :=
    ⟨twoRowPolytabloid q, subsetDeletion_twoRowPolytabloid q⟩
  have hw : w p ≠ 0 := fun h ↦ twoRowPolytabloid_ne_zero p (congrArg Subtype.val h)
  have : Nontrivial (Subrepresentation ρ) := by
    refine ⟨⊥, ⊤, fun he ↦ hw ?_⟩
    have hm : w p ∈ (⊤ : Subrepresentation ρ) := by trivial
    rw [← he] at hm
    exact hm
  have hcyclic (L : Subrepresentation ρ) (hp : w p ∈ L.toSubmodule) : L = ⊤ := by
    have hpoly (q : Fin (k + 1) × Bool ↪ ι) : w q ∈ L.toSubmodule := by
      obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair p q p.injective q.injective
      have hperm : ρ σ (w p) = w q :=
        Subtype.ext (unsignedSubsetRepresentation_polytabloid_of_extends p q σ hσ)
      exact hperm ▸ L.apply_mem_toSubmodule σ hp
    have hmap : S ≤ L.toSubmodule.map S.subtype := by
      change LinearMap.ker (subsetDeletion k) ≤ _
      rw [← span_twoRowPolytabloids_eq_ker_subsetDeletion hcard]
      apply Submodule.span_le.mpr
      rintro _ ⟨q, rfl⟩
      exact ⟨w q, hpoly q, rfl⟩
    apply top_unique
    intro x _
    obtain ⟨y, hy, he⟩ := hmap x.property
    exact (Subtype.ext he : y = x) ▸ hy
  have hanti (j : Fin (k + 1)) : ρ (columnTransposition p j) (w p) = -w p :=
    Subtype.ext (unsignedSubsetRepresentation_columnTransposition_polytabloid p j)
  have hline (x : S) (hx : ∀ j, ρ (columnTransposition p j) x = -x) :
      ∃ c : ℂ, x = c • w p := by
    have hco (j : Fin (k + 1)) :
        unsignedSubsetRepresentation (k + 1) (columnTransposition p j) x.val = -x.val :=
      congrArg Subtype.val (hx j)
    exact ⟨_, Subtype.ext (eq_smul_polytabloid_of_columnTranspositions p x.val hco)⟩
  refine ⟨fun L ↦ ?_⟩
  obtain ⟨L', hcompl⟩ := exists_isCompl L
  have hsup : L.toSubmodule ⊔ L'.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule hcompl.sup_eq_top
  have hinf : L.toSubmodule ⊓ L'.toSubmodule = ⊥ :=
    congrArg Subrepresentation.toSubmodule hcompl.inf_eq_bot
  have hm : w p ∈ L.toSubmodule ⊔ L'.toSubmodule := by rw [hsup]; trivial
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hm
  have hsplit (j : Fin (k + 1)) :
      ρ (columnTransposition p j) y = -y ∧ ρ (columnTransposition p j) z = -z := by
    let g := ρ (columnTransposition p j)
    have hsum : (g y + y) + (g z + z) = 0 := by
      calc
        (g y + y) + (g z + z) = (g y + g z) + (y + z) := by abel
        _ = 0 := by rw [← map_add, hyz, hanti j, neg_add_cancel]
    have hy' : g y + y ∈ L.toSubmodule := L.toSubmodule.add_mem
      (L.apply_mem_toSubmodule (columnTransposition p j) hy) hy
    have hz' : g z + z ∈ L'.toSubmodule := L'.toSubmodule.add_mem
      (L'.apply_mem_toSubmodule (columnTransposition p j) hz) hz
    have he : g y + y = -(g z + z) := eq_neg_of_add_eq_zero_left hsum
    have hyz' : g y + y ∈ L.toSubmodule ⊓ L'.toSubmodule :=
      ⟨hy', he ▸ L'.toSubmodule.neg_mem hz'⟩
    rw [hinf, Submodule.mem_bot] at hyz'
    rw [hyz', zero_add] at hsum
    exact ⟨eq_neg_of_add_eq_zero_left hyz', eq_neg_of_add_eq_zero_left hsum⟩
  by_cases hy₀ : y = 0
  · have hzv : z = w p := by simpa [hy₀] using hyz
    have htop := hcyclic L' (hzv ▸ hz)
    exact Or.inl (by simpa [htop] using hcompl.inf_eq_bot)
  · obtain ⟨c, hc⟩ := hline y (fun j ↦ (hsplit j).1)
    have hc₀ : c ≠ 0 := fun he ↦ hy₀ (by simpa [he] using hc)
    have hmem := L.toSubmodule.smul_mem c⁻¹ hy
    rw [hc, smul_smul, inv_mul_cancel₀ hc₀, one_smul] at hmem
    exact Or.inr (hcyclic L hmem)

section Exterior

variable [LinearOrder ι]

open Module
open scoped TensorProduct

local notation "E" => (ι → ℂ)
local notation "W[" j "]" => (⋀[ℂ]^j E)
local notation "e[" j "]" => Basis.exteriorPower j (Pi.basisFun ℂ ι)

/-- The diagonal exterior-tensor coordinates in the standard exterior basis.

Blueprint: unitary_shimura.two_row_polytabloids
-/
def exteriorTensorDiagonal (j : ℕ) :
    (W[j] ⊗[ℂ] W[j]) →ₗ[ℂ] (powersetCard ι j → ℂ) :=
  LinearMap.pi fun S ↦ (Basis.tensorProduct e[j] e[j]).coord (S, S)

omit [DecidableEq ι] in
private theorem exists_exteriorPower_basis_sign (f : Fin k ↪ ι) :
    ∃ s : ℤˣ, exteriorPower.ιMulti ℂ k (fun j ↦ Pi.basisFun ℂ ι (f j)) =
      ((s : ℤ) : ℂ) • e[k] (powersetCard.ofFinEmb k ι f) := by
  let S := powersetCard.ofFinEmb k ι f
  let r := powersetCard.orderIsoOfFin S
  let e : Fin k ≃ S.val := Equiv.ofBijective
    (fun j ↦ ⟨f j, (powersetCard.mem_ofFinEmb_iff_mem_range k ι f (f j)).mpr ⟨j, rfl⟩⟩)
    (by
      constructor
      · intro i j h
        exact f.injective (congrArg Subtype.val h)
      · intro i
        obtain ⟨j, hj⟩ := (powersetCard.mem_ofFinEmb_iff_mem_range k ι f i.val).mp i.property
        exact ⟨j, Subtype.ext hj⟩)
  let σ : Equiv.Perm (Fin k) := e.trans r.toEquiv.symm
  have hσ (j : Fin k) : (r (σ j) : ι) = f j := by
    change ((r.toEquiv (r.toEquiv.symm (e j))) : ι) = _
    rw [Equiv.apply_symm_apply]
    rfl
  refine ⟨Equiv.Perm.sign σ, ?_⟩
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  let z := exteriorPower.ιMulti ℂ k (fun j ↦ Pi.basisFun ℂ ι (r j))
  change _ = ((Equiv.Perm.sign σ : ℤ) : ℂ) • z
  calc
    _ = Equiv.Perm.sign σ • z := by
      simpa only [Function.comp_def, hσ] using
        (exteriorPower.ιMulti ℂ k).map_perm (fun j ↦ Pi.basisFun ℂ ι (r j)) σ
    _ = _ := (Int.cast_smul_eq_zsmul ℂ (Equiv.Perm.sign σ : ℤ) z).symm

/-- For disjoint coordinate pairs, the exterior tensor square of the wedge
of the vectors with coordinates \(1\) and \(\pm\mathrm{i}\) has the
associated two-row polytabloid as its diagonal.

Blueprint: unitary_shimura.two_row_polytabloids
-/
theorem exteriorTensorDiagonal_isotropicWedgeSquare (p : Fin k × Bool ↪ ι)
    (c : Fin k → ℂ) (hc : ∀ j, c j * c j = -1) :
    let w := exteriorPower.ιMulti ℂ k (fun j ↦
      Pi.basisFun ℂ ι (p (j, false)) + c j • Pi.basisFun ℂ ι (p (j, true)))
    exteriorTensorDiagonal k (w ⊗ₜ[ℂ] w) = twoRowPolytabloid p := by
  classical
  let w := exteriorPower.ιMulti ℂ k (fun j ↦
    Pi.basisFun ℂ ι (p (j, false)) + c j • Pi.basisFun ℂ ι (p (j, true)))
  let a (j : Fin k) (d : Bool) : ℂ := if d then c j else 1
  let v (j : Fin k) (d : Bool) : E := a j d • Pi.basisFun ℂ ι (p (j, d))
  have hsum (j : Fin k) : (∑ d, v j d) =
      Pi.basisFun ℂ ι (p (j, false)) + c j • Pi.basisFun ℂ ι (p (j, true)) := by
    rw [Fintype.sum_bool]
    simp [v, a, add_comm]
  have hsign (ε : Fin k → Bool) :
      ∃ s : ℤˣ, exteriorPower.ιMulti ℂ k (fun j ↦ Pi.basisFun ℂ ι (p (j, ε j))) =
        ((s : ℤ) : ℂ) • e[k] (transversal p ε) :=
    exists_exteriorPower_basis_sign
      ⟨fun j ↦ p (j, ε j), fun _ _ h ↦ congrArg Prod.fst (p.injective h)⟩
  choose s hs using hsign
  let ζ (ε : Fin k → Bool) : ℂ := (∏ j, a j (ε j)) * ((s ε : ℤ) : ℂ)
  have hw : w = ∑ ε : Fin k → Bool, ζ ε • e[k] (transversal p ε) := by
    have h := (exteriorPower.ιMulti ℂ k).toMultilinearMap.map_sum v
    change exteriorPower.ιMulti ℂ k (fun j ↦ ∑ d, v j d) =
      ∑ ε : Fin k → Bool, exteriorPower.ιMulti ℂ k (fun j ↦ v j (ε j)) at h
    simp_rw [hsum] at h
    change w = _ at h
    rw [h]
    apply Finset.sum_congr rfl
    intro ε _
    dsimp only [v, ζ]
    rw [AlternatingMap.map_smul_univ, hs, smul_smul]
  have hζ (ε : Fin k → Bool) : ζ ε * ζ ε = columnSign ε := by
    have hs₂ : ((s ε : ℤ) : ℂ) * ((s ε : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (s ε) with h | h <;> norm_num [h]
    dsimp only [ζ]
    rw [mul_mul_mul_comm, hs₂, mul_one, ← Finset.prod_mul_distrib, columnSign]
    apply Finset.prod_congr rfl
    intro j _
    cases ε j <;> simp [a, hc j]
  have hwcoord (S : powersetCard ι k) :
      e[k].repr w S = ∑ ε : Fin k → Bool, if S = transversal p ε then ζ ε else 0 := by
    change e[k].coord S w = _
    rw [hw, map_sum]
    apply Finset.sum_congr rfl
    intro ε _
    simp only [map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    split_ifs <;> simp_all
  have hpcoord (S : powersetCard ι k) :
      twoRowPolytabloid p S =
        ∑ ε : Fin k → Bool, if S = transversal p ε then columnSign ε else 0 := by
    rw [twoRowPolytabloid, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro ε _
    by_cases h : S = transversal p ε <;> simp [h]
  change exteriorTensorDiagonal k (w ⊗ₜ[ℂ] w) = _
  ext S
  simp only [exteriorTensorDiagonal, LinearMap.pi_apply, Basis.coord_apply,
    Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, hwcoord, hpcoord]
  by_cases hS : ∃ ε, S = transversal p ε
  · obtain ⟨ε, rfl⟩ := hS
    have hsingle (f : (Fin k → Bool) → ℂ) :
        (∑ η : Fin k → Bool, if transversal p ε = transversal p η then f η else 0) = f ε := by
      rw [Finset.sum_eq_single ε]
      · simp
      · intro η _ hη
        exact if_neg ((transversal_injective p).ne hη.symm)
      · simp
    rw [hsingle, hsingle, hζ]
  · push Not at hS
    simp [hS]

end Exterior

end Langlands.RealCoveringGroups
