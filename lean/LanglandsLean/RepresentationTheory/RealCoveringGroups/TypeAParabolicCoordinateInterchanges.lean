import Mathlib.Data.Real.Basic
import Mathlib.Data.List.Pairwise
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Relation

/-! # Interblock coordinate interchanges in type A -/

namespace Langlands.RealCoveringGroups

open Relation

/-- An adjacent interchange from block one followed by block zero, with
nonnegative coroot value different from one. -/
def typeAParabolicAdjacentInterchange {J : Type*} (b : J → Bool) (lam : J → ℝ)
    (u v : List J) : Prop :=
  ∃ (p q : List J) (x y : J), b x = true ∧ b y = false ∧ lam y ≤ lam x ∧
    lam x - lam y ≠ 1 ∧ u = p ++ (x :: y :: q) ∧ v = p ++ (y :: x :: q)

/-- The parameter of a position is the real parameter of its label, extended
by zero outside the list. -/
def typeAListInducingCoordinates {J : Type*} {n : ℕ} (lam : J → ℝ)
    (u : List J) (i : Fin n) : ℝ :=
  (u[i.val]?.map lam).getD 0

/-- An admissible interchange exchanges the two displayed labels and
the coroot value is their literal parameter difference. -/
theorem typeAParabolicAdjacentInterchange_inducingCoordinates_with_labels {J : Type*} {n : ℕ}
    {b : J → Bool} {lam : J → ℝ} {u v : List J} (hu : u.length = n)
    (h : typeAParabolicAdjacentInterchange b lam u v) :
    v.length = n ∧ ∃ i j : Fin n, j.val = i.val + 1 ∧
      typeAListInducingCoordinates lam v = typeAListInducingCoordinates lam u ∘ Equiv.swap i j ∧
      0 ≤ typeAListInducingCoordinates lam u i - typeAListInducingCoordinates lam u j ∧
      typeAListInducingCoordinates lam u i - typeAListInducingCoordinates lam u j ≠ 1 ∧
      ∃ x ∈ u, ∃ y ∈ u, b x = true ∧ b y = false ∧
        typeAListInducingCoordinates lam u i - typeAListInducingCoordinates lam u j =
          lam x - lam y := by
  classical
  obtain ⟨p, q, x, y, hx, hy, hle, hgap, rfl, rfl⟩ := h
  simp only [List.length_append, List.length_cons] at hu
  let i : Fin n := ⟨p.length, by omega⟩
  let j : Fin n := ⟨p.length + 1, by omega⟩
  have hij : i ≠ j := fun h ↦ by
    have he := congrArg Fin.val h
    simp [i, j] at he
  have hi (a c : J) : typeAListInducingCoordinates lam (p ++ a :: c :: q) i = lam a := by
    simp [typeAListInducingCoordinates, i]
  have hj (a c : J) : typeAListInducingCoordinates lam (p ++ a :: c :: q) j = lam c := by
    have hd : p.length + 1 - p.length = 1 := by omega
    simp [typeAListInducingCoordinates, j, hd]
  refine ⟨by simpa using hu, i, j, rfl, ?_, ?_, ?_, x, by simp, y, by simp, hx, hy, ?_⟩
  · funext k
    by_cases hki : k = i
    · subst k
      simp [Function.comp_apply, hi, hj]
    by_cases hkj : k = j
    · subst k
      simp [Function.comp_apply, hi, hj]
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]
    have hai : k.val ≠ p.length := fun h ↦ hki (Fin.ext h)
    have haj : k.val ≠ p.length + 1 := fun h ↦ hkj (Fin.ext h)
    by_cases hk : k.val < p.length
    · simp [typeAListInducingCoordinates, List.getElem?_append_left hk]
    · have hk' : p.length ≤ k.val := Nat.le_of_not_gt hk
      have hk'' : k.val - p.length = (k.val - p.length - 2) + 2 := by omega
      simp only [typeAListInducingCoordinates, List.getElem?_append_right hk']
      rw [hk'']
      simp only [List.getElem?_cons_succ]
  · simpa only [hi, hj] using sub_nonneg.mpr hle
  · simpa only [hi, hj] using hgap
  · rw [hi, hj]

/-- An admissible label interchange exchanges consecutive inducing
coordinates with nonnegative coroot value different from one.

Blueprint: unitary_shimura.type_a_parabolic_coordinate_interchanges
-/
theorem typeAParabolicAdjacentInterchange_inducingCoordinates {J : Type*} {n : ℕ}
    {b : J → Bool} {lam : J → ℝ} {u v : List J} (hu : u.length = n)
    (h : typeAParabolicAdjacentInterchange b lam u v) :
    v.length = n ∧ ∃ i j : Fin n, j.val = i.val + 1 ∧
      typeAListInducingCoordinates lam v = typeAListInducingCoordinates lam u ∘ Equiv.swap i j ∧
      0 ≤ typeAListInducingCoordinates lam u i - typeAListInducingCoordinates lam u j ∧
      typeAListInducingCoordinates lam u i - typeAListInducingCoordinates lam u j ≠ 1 := by
  obtain ⟨hv, i, j, he, hswap, hp, ho, _⟩ :=
    typeAParabolicAdjacentInterchange_inducingCoordinates_with_labels hu h
  exact ⟨hv, i, j, he, hswap, hp, ho⟩

private theorem typeAParabolicAdjacentInterchange_cons {J : Type*} {b : J → Bool} {lam : J → ℝ}
    {u v : List J} (x : J) (h : ReflTransGen (typeAParabolicAdjacentInterchange b lam) u v) :
    ReflTransGen (typeAParabolicAdjacentInterchange b lam) (x :: u) (x :: v) := by
  refine h.lift (x :: ·) ?_
  rintro _ _ ⟨p, q, a, c, ha, hc, hle, hgap, rfl, rfl⟩
  exact ⟨x :: p, q, a, c, ha, hc, hle, hgap, rfl, rfl⟩

private theorem typeAParabolicAdjacentInterchange_move {J : Type*} {b : J → Bool} {lam : J → ℝ}
    (x : J) (hx : b x = true) (u v : List J)
    (h : ∀ y ∈ u, b y = false ∧ lam y ≤ lam x ∧ lam x - lam y ≠ 1) :
    ReflTransGen (typeAParabolicAdjacentInterchange b lam) (x :: (u ++ v)) (u ++ (x :: v)) := by
  induction u with
  | nil => exact .refl
  | cons y u ih =>
    obtain ⟨hy, hle, hgap⟩ := h y List.mem_cons_self
    have hstep : typeAParabolicAdjacentInterchange b lam
        (x :: y :: (u ++ v)) (y :: x :: (u ++ v)) :=
      ⟨[], u ++ v, x, y, hx, hy, hle, hgap, rfl, rfl⟩
    have hu := ih (fun z hz ↦ h z (List.mem_cons_of_mem _ hz))
    exact (ReflTransGen.single hstep).trans (typeAParabolicAdjacentInterchange_cons y hu)

/-- A weakly decreasing list can be separated into its two blocks while
preserving their internal order by admissible interchanges.

Blueprint: unitary_shimura.type_a_parabolic_coordinate_interchanges
-/
theorem typeAParabolicAdjacentInterchange_separate {J : Type*} (b : J → Bool) (lam : J → ℝ)
    (l : List J) (hord : l.Pairwise fun x y ↦ lam y ≤ lam x)
    (hgap : ∀ x ∈ l, ∀ y ∈ l, b x ≠ b y → lam x - lam y ≠ 1) :
    ReflTransGen (typeAParabolicAdjacentInterchange b lam) l
      (l.filter (fun x ↦ !(b x)) ++ l.filter b) := by
  induction l with
  | nil => exact .refl
  | cons x l ih =>
    obtain ⟨hxord, hlord⟩ := List.pairwise_cons.mp hord
    have hlgap (u : J) (hu : u ∈ l) (v : J) (hv : v ∈ l) :
        b u ≠ b v → lam u - lam v ≠ 1 :=
      hgap u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)
    have htail := typeAParabolicAdjacentInterchange_cons x (ih hlord hlgap)
    cases hx : b x with
    | false => simpa [List.filter_cons, hx] using htail
    | true =>
      have hmov := typeAParabolicAdjacentInterchange_move x hx (l.filter (fun y ↦ !(b y)))
        (l.filter b) (fun y hy ↦ by
          obtain ⟨hyl, hc⟩ := List.mem_filter.mp hy
          have hyb : b y = false := by simpa using hc
          exact ⟨hyb, hxord y hyl,
            hgap x List.mem_cons_self y (List.mem_cons_of_mem _ hyl) (by simp [hx, hyb])⟩)
      simpa [List.filter_cons, hx] using htail.trans hmov

/-- Reversing both lists reverses the direction of an admissible interchange. -/
theorem typeAParabolicAdjacentInterchange_reverse {J : Type*} {b : J → Bool} {lam : J → ℝ}
    {u v : List J} (h : typeAParabolicAdjacentInterchange b lam u v) :
    typeAParabolicAdjacentInterchange b lam v.reverse u.reverse := by
  obtain ⟨p, q, x, y, hx, hy, hle, hgap, rfl, rfl⟩ := h
  exact ⟨q.reverse, p.reverse, x, y, hx, hy, hle, hgap,
    by simp [List.reverse_append, List.reverse_cons, List.append_assoc],
    by simp [List.reverse_append, List.reverse_cons, List.append_assoc]⟩

/-- Reversal gives a directed sequence with the order of the interchanges
reversed.

Blueprint: unitary_shimura.type_a_parabolic_coordinate_interchanges
-/
theorem typeAParabolicAdjacentInterchange_reverse_chain {J : Type*} {b : J → Bool} {lam : J → ℝ}
    {u v : List J} (h : ReflTransGen (typeAParabolicAdjacentInterchange b lam) u v) :
    ReflTransGen (typeAParabolicAdjacentInterchange b lam) v.reverse u.reverse := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ReflTransGen.head (typeAParabolicAdjacentInterchange_reverse hstep) ih

end Langlands.RealCoveringGroups
