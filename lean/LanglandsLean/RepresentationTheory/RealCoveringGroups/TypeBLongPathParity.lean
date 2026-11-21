import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The long simple coordinates of the type B commutator pairing

On a path with `n` vertices, pad the coordinates at both ends by zero.
Over `ZMod 2`, the adjacency equation identifies coordinates two positions
apart. The last long coordinate is the additional global-center equation.
-/

namespace Langlands.RealCoveringGroups

/-- The zero boundary values and the adjacency equation for a path of `n`
vertices with coordinates in the field of two elements. -/
def IsTypeBLongPathSolution {n : ℕ} (f : Fin (n + 2) → ZMod 2) : Prop :=
  f 0 = 0 ∧ f (Fin.last (n + 1)) = 0 ∧
    ∀ k : Fin n, f ⟨k, by omega⟩ = f ⟨(k : ℕ) + 2, by omega⟩

/-- Each coordinate is determined by its parity and the first long coordinate.

Blueprint: unitary_shimura.type_b_long_path_parity
-/
theorem typeBLongPathSolution_apply {n : ℕ} {f : Fin (n + 2) → ZMod 2}
    (hf : IsTypeBLongPathSolution f) (k : Fin (n + 2)) :
    f k = if (k : ℕ) % 2 = 0 then 0 else f ⟨1, by omega⟩ := by
  obtain ⟨k, hk⟩ := k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h₀ : k = 0
    · subst k
      simpa using hf.1
    by_cases h₁ : k = 1
    · subst k
      rfl
    have hkn : k - 2 < n := by omega
    have hk' : k - 2 < k := by omega
    have he : (⟨k - 2 + 2, by omega⟩ : Fin (n + 2)) = ⟨k, hk⟩ := by
      apply Fin.ext
      change k - 2 + 2 = k
      omega
    have hstep := hf.2.2 ⟨k - 2, hkn⟩
    change f ⟨k - 2, by omega⟩ = f ⟨k - 2 + 2, by omega⟩ at hstep
    rw [he] at hstep
    have hmod : (k - 2) % 2 = k % 2 := by omega
    exact hstep.symm.trans (by simpa only [hmod] using ih (k - 2) hk' (by omega))

/-- The boundary equation permits any first coordinate precisely when the
number of vertices is odd. -/
def typeBLongPathSolutionEquiv (n : ℕ) :
    {f : Fin (n + 2) → ZMod 2 // IsTypeBLongPathSolution f} ≃
      {a : ZMod 2 // n % 2 = 1 ∨ a = 0} where
  toFun f := ⟨f.val ⟨1, by omega⟩, by
    by_cases hn : n % 2 = 1
    · exact Or.inl hn
    · refine Or.inr ?_
      have hmod : (n + 1) % 2 ≠ 0 := by omega
      have h := typeBLongPathSolution_apply f.property (Fin.last (n + 1))
      rw [Fin.val_last, if_neg hmod, f.property.2.1] at h
      exact h.symm⟩
  invFun a := ⟨fun k ↦ if (k : ℕ) % 2 = 0 then 0 else a.val, by
    refine ⟨rfl, ?_, fun k ↦ ?_⟩
    · rcases a.property with hn | ha
      · have hmod : (n + 1) % 2 = 0 := by omega
        simp only [Fin.val_last, if_pos hmod]
      · simp only [ha, ite_self]
    · have hmod : ((k : ℕ) + 2) % 2 = (k : ℕ) % 2 := by omega
      simp only [hmod]⟩
  left_inv f := Subtype.ext (funext fun k ↦ (typeBLongPathSolution_apply f.property k).symm)
  right_inv _ := Subtype.ext rfl

/-- The radical of the long path adjacency pairing has two elements for odd
`n` and one element for even `n`.

Blueprint: unitary_shimura.type_b_long_path_parity
-/
theorem natCard_typeBLongPathSolution (n : ℕ) :
    Nat.card {f : Fin (n + 2) → ZMod 2 // IsTypeBLongPathSolution f} =
      if n % 2 = 1 then 2 else 1 := by
  rw [Nat.card_congr (typeBLongPathSolutionEquiv n)]
  split_ifs with hn
  · rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ ↦ Or.inl hn)),
      Nat.card_eq_fintype_card, ZMod.card]
  · let : Nonempty {a : ZMod 2 // n % 2 = 1 ∨ a = 0} := ⟨⟨0, Or.inr rfl⟩⟩
    let : Subsingleton {a : ZMod 2 // n % 2 = 1 ∨ a = 0} :=
      ⟨fun a b ↦ Subtype.ext
        ((a.property.resolve_left hn).trans (b.property.resolve_left hn).symm)⟩
    exact Nat.card_unique

/-- The global-center equation on the last long coordinate kills the radical
of the path adjacency pairing.

Blueprint: unitary_shimura.type_b_long_path_parity
-/
theorem typeBLongPathSolution_eq_zero_of_last_long {n : ℕ} {f : Fin (n + 2) → ZMod 2}
    (hf : IsTypeBLongPathSolution f) (hlast : f ⟨n, by omega⟩ = 0) : f = 0 := by
  have hfirst : f ⟨1, by omega⟩ = 0 := by
    by_cases hn : n % 2 = 1
    · have hmod : n % 2 ≠ 0 := by omega
      simpa only [if_neg hmod, hlast] using
        (typeBLongPathSolution_apply hf ⟨n, by omega⟩).symm
    · exact (typeBLongPathSolutionEquiv n ⟨f, hf⟩).property.resolve_left hn
  funext k
  simp only [typeBLongPathSolution_apply hf k, hfirst, ite_self, Pi.zero_apply]

/-- Number the long simple roots from one through `n`, and put zero at
every position outside that interval. The last coordinate of `x` is the
short simple coordinate. -/
def typeBLongPathPadding {n : ℕ} (x : Fin (n + 1) → ZMod 2) (k : ℕ) : ZMod 2 :=
  if hk : 0 < k ∧ k ≤ n then x ⟨k - 1, by omega⟩ else 0

private theorem typeBCartan_entry_mod_two {n : ℕ} (i j : Fin (n + 1)) :
    (↑(CartanMatrix.B (n + 1) i j) : ZMod 2) =
      if ((i : ℕ) + 1 = (j : ℕ) ∧ (j : ℕ) < n) ∨ (j : ℕ) + 1 = (i : ℕ)
      then 1 else 0 := by
  simp only [CartanMatrix.B, Matrix.of_apply]
  split_ifs <;> first | decide | omega

open scoped Matrix in
/-- Modulo two, the Cartan row at position `i` is the sum of the two
neighboring long coordinates, with the boundary values supplied by zero.

Blueprint: unitary_shimura.type_b_long_path_parity
-/
theorem typeBCartan_mulVec_mod_two {n : ℕ} (x : Fin (n + 1) → ZMod 2)
    (i : Fin (n + 1)) :
    ((CartanMatrix.B (n + 1)).map (Int.castRingHom (ZMod 2)) *ᵥ x) i =
      typeBLongPathPadding x i + typeBLongPathPadding x ((i : ℕ) + 2) := by
  classical
  have hentry (j : Fin (n + 1)) :
      (↑(CartanMatrix.B (n + 1) i j) : ZMod 2) * x j =
        (if (j : ℕ) + 1 = (i : ℕ) then x j else 0) +
        (if (i : ℕ) + 1 = (j : ℕ) ∧ (j : ℕ) < n then x j else 0) := by
    rw [typeBCartan_entry_mod_two]
    split_ifs <;> simp_all
    omega
  have hprev : (∑ j : Fin (n + 1), if (j : ℕ) + 1 = (i : ℕ) then x j else 0) =
      typeBLongPathPadding x i := by
    by_cases hi : 0 < (i : ℕ)
    · have hb : 0 < (i : ℕ) ∧ (i : ℕ) ≤ n := by omega
      let j₀ : Fin (n + 1) := ⟨(i : ℕ) - 1, by omega⟩
      have he (j : Fin (n + 1)) : (j : ℕ) + 1 = (i : ℕ) ↔ j = j₀ := by
        rw [Fin.ext_iff]
        change (j : ℕ) + 1 = (i : ℕ) ↔ (j : ℕ) = (i : ℕ) - 1
        omega
      simp only [he, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        typeBLongPathPadding, dif_pos hb, j₀]
    · have he (j : Fin (n + 1)) : ¬ (j : ℕ) + 1 = (i : ℕ) := by omega
      simp [he, typeBLongPathPadding, hi]
  have hnext : (∑ j : Fin (n + 1), if (i : ℕ) + 1 = (j : ℕ) ∧ (j : ℕ) < n
      then x j else 0) = typeBLongPathPadding x ((i : ℕ) + 2) := by
    by_cases hi : (i : ℕ) + 1 < n
    · let j₀ : Fin (n + 1) := ⟨(i : ℕ) + 1, by omega⟩
      have he (j : Fin (n + 1)) : (i : ℕ) + 1 = (j : ℕ) ∧ (j : ℕ) < n ↔ j = j₀ := by
        rw [Fin.ext_iff]
        change (i : ℕ) + 1 = (j : ℕ) ∧ (j : ℕ) < n ↔ (j : ℕ) = (i : ℕ) + 1
        omega
      have hb : 0 < (i : ℕ) + 2 ∧ (i : ℕ) + 2 ≤ n := by omega
      have hsub : (i : ℕ) + 2 - 1 = (i : ℕ) + 1 := by omega
      simp only [he, Finset.sum_ite_eq', Finset.mem_univ, if_true, typeBLongPathPadding,
        dif_pos hb, j₀, hsub]
    · have he (j : Fin (n + 1)) : ¬ ((i : ℕ) + 1 = (j : ℕ) ∧ (j : ℕ) < n) := by omega
      have hb : ¬ (0 < (i : ℕ) + 2 ∧ (i : ℕ) + 2 ≤ n) := by omega
      simp only [he, if_false, Finset.sum_const_zero, typeBLongPathPadding, dif_neg hb]
  change (∑ j : Fin (n + 1), (↑(CartanMatrix.B (n + 1) i j) : ZMod 2) * x j) = _
  simp only [hentry, Finset.sum_add_distrib, hprev, hnext]

open scoped Matrix in
/-- The vanishing of the long Cartan rows is exactly the padded path
equation over the field of two elements.

Blueprint: unitary_shimura.type_b_long_path_parity
-/
theorem typeBLongPathSolution_iff_long_cartan_rows {n : ℕ} (x : Fin (n + 1) → ZMod 2) :
    IsTypeBLongPathSolution (fun k : Fin (n + 2) ↦ typeBLongPathPadding x k) ↔
      ∀ i : Fin n, ((CartanMatrix.B (n + 1)).map (Int.castRingHom (ZMod 2)) *ᵥ x) i.castSucc = 0 := by
  have hzero (a b : ZMod 2) : a + b = 0 ↔ a = b := by decide +revert
  have hl : ¬ (0 < n + 1 ∧ n + 1 ≤ n) := by omega
  simp only [IsTypeBLongPathSolution, Fin.val_zero, Fin.val_last, typeBCartan_mulVec_mod_two,
    Fin.val_castSucc, hzero]
  have h₀ : typeBLongPathPadding x 0 = 0 := rfl
  have h₁ : typeBLongPathPadding x (n + 1) = 0 := by simp only [typeBLongPathPadding, dif_neg hl]
  simp only [h₀, h₁, true_and]

open scoped Matrix in
/-- The vanishing of all type B Cartan rows is equivalent to vanishing of
every long simple coordinate.

Blueprint: unitary_shimura.type_b_long_path_parity
-/
theorem typeBCartan_mulVec_mod_two_eq_zero_iff {n : ℕ} (x : Fin (n + 1) → ZMod 2) :
    ((CartanMatrix.B (n + 1)).map (Int.castRingHom (ZMod 2)) *ᵥ x) = 0 ↔
      ∀ i : Fin n, x i.castSucc = 0 := by
  constructor
  · intro hx i
    have hf := (typeBLongPathSolution_iff_long_cartan_rows x).mpr (fun j ↦ congrFun hx j.castSucc)
    have hl := congrFun hx (Fin.last n)
    have hb : ¬ (0 < n + 2 ∧ n + 2 ≤ n) := by omega
    simp only [typeBCartan_mulVec_mod_two, Fin.val_last, show typeBLongPathPadding x (n + 2) = 0 by
      simp only [typeBLongPathPadding, dif_neg hb], add_zero, Pi.zero_apply] at hl
    have hp := typeBLongPathSolution_eq_zero_of_last_long hf hl
    have h := congrFun hp ⟨(i : ℕ) + 1, by omega⟩
    have hi : 0 < (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ n := by omega
    change x ⟨(i : ℕ), by omega⟩ = 0
    simpa only [typeBLongPathPadding, dif_pos hi, Nat.add_sub_cancel, Pi.zero_apply] using h
  · intro hx
    have hp (k : ℕ) : typeBLongPathPadding x k = 0 := by
      unfold typeBLongPathPadding
      split
      · rename_i hk
        exact hx (⟨k - 1, by omega⟩ : Fin n)
      · rfl
    funext i
    simp only [typeBCartan_mulVec_mod_two, hp, add_zero, Pi.zero_apply]

private theorem typeBLongPathPadding_lastCases {n : ℕ} {f : Fin (n + 2) → ZMod 2}
    (hf : IsTypeBLongPathSolution f) (a : ZMod 2) :
    (fun k : Fin (n + 2) ↦ typeBLongPathPadding
      (Fin.lastCases a (fun i : Fin n ↦ f ⟨(i : ℕ) + 1, by omega⟩)) k) = f := by
  funext k
  unfold typeBLongPathPadding
  split
  · rename_i hk
    let j : Fin n := ⟨(k : ℕ) - 1, by omega⟩
    change Fin.lastCases a (fun i : Fin n ↦ f ⟨(i : ℕ) + 1, by omega⟩) j.castSucc = f k
    rw [Fin.lastCases_castSucc]
    congr 1
    apply Fin.ext
    change (k : ℕ) - 1 + 1 = (k : ℕ)
    omega
  · rename_i hk
    have he : (k : ℕ) = 0 ∨ (k : ℕ) = n + 1 := by omega
    rcases he with h | h
    · have e : k = 0 := Fin.ext h
      rw [e, hf.1]
    · have e : k = Fin.last (n + 1) := Fin.ext h
      rw [e, hf.2.1]

open scoped Matrix in
/-- The short simple coordinate is independent of the long path radical. -/
def typeBLongCartanKernelEquiv (n : ℕ) :
    {x : Fin (n + 1) → ZMod 2 //
      ∀ i : Fin n, ((CartanMatrix.B (n + 1)).map (Int.castRingHom (ZMod 2)) *ᵥ x) i.castSucc = 0} ≃
      {f : Fin (n + 2) → ZMod 2 // IsTypeBLongPathSolution f} × ZMod 2 where
  toFun x := ⟨⟨fun k ↦ typeBLongPathPadding x.val k,
    (typeBLongPathSolution_iff_long_cartan_rows x.val).mpr x.property⟩, x.val (Fin.last n)⟩
  invFun v := by
    let x : Fin (n + 1) → ZMod 2 :=
      Fin.lastCases v.2 (fun i : Fin n ↦ v.1.val ⟨(i : ℕ) + 1, by omega⟩)
    refine ⟨x, (typeBLongPathSolution_iff_long_cartan_rows x).mp ?_⟩
    rw [typeBLongPathPadding_lastCases v.1.property v.2]
    exact v.1.property
  left_inv x := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.lastCases_last]
    · have hj : 0 < (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ n := by omega
      simp only [Fin.lastCases_castSucc, typeBLongPathPadding, dif_pos hj, Nat.add_sub_cancel]
      rfl
  right_inv v := by
    apply Prod.ext
    · exact Subtype.ext (typeBLongPathPadding_lastCases v.1.property v.2)
    · simp only [Fin.lastCases_last]

open scoped Matrix in
/-- The cardinality of the radical in projected simple-endpoint coordinates.
The total type B rank is `n + 1`.

Blueprint: unitary_shimura.type_b_long_path_parity
-/
theorem natCard_typeBLongCartanKernel (n : ℕ) :
    Nat.card {x : Fin (n + 1) → ZMod 2 //
      ∀ i : Fin n, ((CartanMatrix.B (n + 1)).map (Int.castRingHom (ZMod 2)) *ᵥ x) i.castSucc = 0} =
      (if n % 2 = 1 then 2 else 1) * 2 := by
  rw [Nat.card_congr (typeBLongCartanKernelEquiv n), Nat.card_prod, natCard_typeBLongPathSolution,
    Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card]

end Langlands.RealCoveringGroups
