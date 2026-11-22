import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.MapFold
import Mathlib.Tactic

/-!
# The parameter comparison in the proof of Theorem 14.2

Home entry: `unitary_shimura.theta_parameter_comparison`.
Coordinates are complex numbers. A real-coordinate bound applies only to
coordinates with zero imaginary part. Equality of the multisets of squares
is proved equivalent to permutation and independent changes of sign.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

/-- The tuple `ρₘ = (1/2, 3/2, ..., m - 1/2)`, including the empty tuple.

Blueprint: unitary_shimura.theta_parameter_comparison
-/
def rhoCoordinates (m : ℕ) (i : Fin m) : ℂ := (i.val : ℂ) + 1 / 2

/-- Two tuples are equivalent under signed permutations when a bijection
of positions identifies each coordinate with the corresponding coordinate
or its negative.

Blueprint: unitary_shimura.theta_parameter_comparison
-/
def SignedCoordinateEquivalent {n : ℕ} (ν lam : Fin n → ℂ) : Prop :=
  ∃ e : Equiv.Perm (Fin n), ∀ i, ν i = lam (e i) ∨ ν i = -lam (e i)

/-- The finite multiset of the squares of the coordinates, with multiplicity.

Blueprint: unitary_shimura.theta_parameter_comparison
-/
def coordinateSquares {n : ℕ} (ν : Fin n → ℂ) : Multiset ℂ :=
  (List.ofFn ν : Multiset ℂ).map (fun z ↦ z ^ 2)

theorem mem_coordinateSquares {n : ℕ} {ν : Fin n → ℂ} {z : ℂ} :
    z ∈ coordinateSquares ν ↔ ∃ i, (ν i) ^ 2 = z := by
  simp [coordinateSquares, List.mem_ofFn]

theorem coordinateSquares_append {n m : ℕ} (ν : Fin n → ℂ) (lam : Fin m → ℂ) :
    coordinateSquares (Fin.append ν lam) = coordinateSquares ν + coordinateSquares lam := by
  simp [coordinateSquares, List.ofFn_fin_append]

/-- Equality of the multisets of squares is exactly signed-permutation
equivalence, including repeated coordinates and zero coordinates.

Blueprint: unitary_shimura.theta_parameter_comparison
-/
theorem coordinateSquares_eq_iff {n : ℕ} (ν lam : Fin n → ℂ) :
    coordinateSquares ν = coordinateSquares lam ↔ SignedCoordinateEquivalent ν lam := by
  classical
  let f : Fin n → ℂ := fun i ↦ (ν i) ^ 2
  let g : Fin n → ℂ := fun i ↦ (lam i) ^ 2
  have hform (μ : Fin n → ℂ) :
      coordinateSquares μ = (List.ofFn (fun i ↦ (μ i) ^ 2) : Multiset ℂ) := by
    change ((List.ofFn μ).map (fun z ↦ z ^ 2) : Multiset ℂ) = _
    rw [List.map_ofFn]
    rfl
  constructor
  · intro h
    have hp : (List.ofFn f).Perm (List.ofFn g) :=
      Multiset.coe_eq_coe.mp (by simpa only [hform] using h)
    let a : Fin n ≃ Fin (List.ofFn f).length := finCongr (List.length_ofFn.symm)
    let b : Fin n ≃ Fin (List.ofFn g).length := finCongr (List.length_ofFn.symm)
    let p : Fin (List.ofFn f).length ≃ Fin (List.ofFn g).length :=
      { toFun := hp.idxBij
        invFun := hp.symm.idxBij
        left_inv := hp.idxBij_symm_leftInverse_idxBij
        right_inv := hp.idxBij_leftInverse_idxBij_symm }
    let e : Equiv.Perm (Fin n) := a.trans (p.trans b.symm)
    refine ⟨e, fun i ↦ ?_⟩
    have hi := hp.getElem_idxBij_eq_getElem (a i)
    have hs : (lam (e i)) ^ 2 = (ν i) ^ 2 := by
      simp only [List.getElem_ofFn] at hi
      change (lam _ : ℂ) ^ 2 = (ν _ : ℂ) ^ 2 at hi
      convert hi using 2 <;> congr 1
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hs.symm
  · rintro ⟨e, he⟩
    have hs : f = g ∘ e := by
      funext i
      exact sq_eq_sq_iff_eq_or_eq_neg.mpr (he i)
    rw [hform, hform]
    apply Multiset.coe_eq_coe.mpr
    change (List.ofFn f).Perm (List.ofFn g)
    rw [hs]
    exact e.ofFn_comp_perm g

/-- A common tuple can be cancelled from an equality of signed-coordinate orbits.

Blueprint: unitary_shimura.theta_parameter_comparison
-/
theorem signedCoordinateEquivalent_of_append {n m : ℕ}
    (ν lam : Fin n → ℂ) (γ : Fin m → ℂ)
    (h : coordinateSquares (Fin.append ν γ) = coordinateSquares (Fin.append lam γ)) :
    SignedCoordinateEquivalent ν lam := by
  apply (coordinateSquares_eq_iff ν lam).mp
  simpa only [coordinateSquares_append, add_left_inj] using h

private theorem real_bound_of_square_mem {n : ℕ} (ν : Fin n → ℂ) (B r : ℝ)
    (hr : 0 ≤ r) (hB : ∀ i, (ν i).im = 0 → |(ν i).re| ≤ B)
    (h : (r : ℂ) ^ 2 ∈ coordinateSquares ν) : r ≤ B := by
  obtain ⟨i, hi⟩ := mem_coordinateSquares.mp h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with hi | hi
  · have him : (ν i).im = 0 := by rw [hi]; simp
    have h := hB i him
    simpa only [hi, Complex.ofReal_re, abs_of_nonneg hr] using h
  · have him : (ν i).im = 0 := by rw [hi]; simp
    have h := hB i him
    simpa only [hi, Complex.neg_re, Complex.ofReal_re, abs_neg, abs_of_nonneg hr] using h

private theorem rho_square_mem (s : ℕ) (hs : 0 < s) :
    (((s : ℝ) - 1 / 2 : ℝ) : ℂ) ^ 2 ∈ coordinateSquares (rhoCoordinates s) := by
  apply mem_coordinateSquares.mpr
  refine ⟨⟨s - 1, by omega⟩, ?_⟩
  have hcast : ((s - 1 : ℕ) : ℂ) = (s : ℂ) - 1 :=
    by rw [Nat.cast_sub (by omega : 1 ≤ s)]; norm_num
  simp only [rhoCoordinates, hcast, Complex.ofReal_sub, Complex.ofReal_natCast,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

private theorem not_mem_rho_squares {s : ℕ} {r : ℝ}
    (hr : (s : ℝ) - 1 / 2 < r) (_hr0 : 0 ≤ r) :
    (r : ℂ) ^ 2 ∉ coordinateSquares (rhoCoordinates s) := by
  intro h
  obtain ⟨i, hi⟩ := mem_coordinateSquares.mp h
  have his : (i.val : ℝ) + 1 ≤ s := by exact_mod_cast i.isLt
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with hi | hi
  · have hre := congrArg Complex.re hi
    simp [rhoCoordinates] at hre
    linarith
  · have hre := congrArg Complex.re hi
    simp [rhoCoordinates] at hre
    have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    linarith

/-- Facts 0(a) and 0(b), together with the infinitesimal-character equality,
force the auxiliary rank in Li's theorem to be the original rank.
Only real coordinates are bounded; nonreal coordinates remain unrestricted.

Blueprint: unitary_shimura.theta_parameter_comparison
-/
theorem theta_auxiliary_rank_eq {n m l : ℕ} (hm : n + 2 ≤ m) (hl : 2 * l ≤ n + m)
    (ν : Fin n → ℂ) (lam : Fin l → ℂ)
    (hν : ∀ i, (ν i).im = 0 → |(ν i).re| ≤ (n : ℝ) - 1 / 2)
    (hlam : ∀ i, (lam i).im = 0 → |(lam i).re| ≤ (l : ℝ) - 1 / 2)
    (hchar : coordinateSquares lam + coordinateSquares (rhoCoordinates (n + m - l)) =
      coordinateSquares ν + coordinateSquares (rhoCoordinates m)) : l = n := by
  have hnl : n ≤ l := by
    by_contra h
    have hln : l < n := by omega
    have hsm : m < n + m - l := by omega
    have hs : 0 < n + m - l := by omega
    have hmem : ((((n + m - l : ℕ) : ℝ) - 1 / 2 : ℝ) : ℂ) ^ 2 ∈
        coordinateSquares lam + coordinateSquares (rhoCoordinates (n + m - l)) :=
      Multiset.mem_add.mpr (Or.inr (rho_square_mem (n + m - l) hs))
    rw [hchar] at hmem
    have hcast : (m : ℝ) < (n + m - l : ℕ) := by exact_mod_cast hsm
    have h0 : 0 ≤ (n + m - l : ℕ) - (1 / 2 : ℝ) := by
      have : (1 : ℝ) ≤ (n + m - l : ℕ) := by exact_mod_cast hs
      linarith
    have hnot := not_mem_rho_squares (s := m) (by linarith :
      (m : ℝ) - 1 / 2 < (n + m - l : ℕ) - (1 / 2 : ℝ)) h0
    have hbound := real_bound_of_square_mem ν ((n : ℝ) - 1 / 2)
      ((n + m - l : ℕ) - (1 / 2 : ℝ)) h0 hν
      ((Multiset.mem_add.mp hmem).resolve_right hnot)
    have hnm : (n : ℝ) ≤ m := by exact_mod_cast (by omega : n ≤ m)
    linarith
  have hln : l ≤ n := by
    by_contra h
    have hnl' : n < l := by omega
    have hlm : l < m := by omega
    have hsm : n + m - l < m := by omega
    have hm0 : 0 < m := by omega
    have hmem : ((((m : ℕ) : ℝ) - 1 / 2 : ℝ) : ℂ) ^ 2 ∈
        coordinateSquares ν + coordinateSquares (rhoCoordinates m) :=
      Multiset.mem_add.mpr (Or.inr (rho_square_mem m hm0))
    rw [← hchar] at hmem
    have hcast : (n + m - l : ℕ) < (m : ℝ) := by exact_mod_cast hsm
    have h0 : 0 ≤ (m : ℝ) - 1 / 2 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      linarith
    have hnot := not_mem_rho_squares (s := n + m - l) (by linarith :
      (n + m - l : ℕ) - (1 / 2 : ℝ) < (m : ℝ) - 1 / 2) h0
    have hbound := real_bound_of_square_mem lam ((l : ℝ) - 1 / 2)
      ((m : ℝ) - 1 / 2) h0 hlam
      ((Multiset.mem_add.mp hmem).resolve_right hnot)
    have hlm' : (l : ℝ) < m := by exact_mod_cast hlm
    linarith
  omega

/-- A bound below the chosen auxiliary rank and the metaplectic bound
force equality of ranks. The original parameter need not satisfy an
orthogonal unitarity bound. -/
theorem theta_auxiliary_rank_eq_of_real_bound {n m l : ℕ} (hm : n + 2 ≤ m) (hl : 2 * l ≤ n + m)
    (ν : Fin n → ℂ) (lam : Fin l → ℂ)
    (hν : ∀ i, (ν i).im = 0 → |(ν i).re| ≤ (m : ℝ) - 1 / 2)
    (hlam : ∀ i, (lam i).im = 0 → |(lam i).re| ≤ (l : ℝ) - 1 / 2)
    (hchar : coordinateSquares lam + coordinateSquares (rhoCoordinates (n + m - l)) =
      coordinateSquares ν + coordinateSquares (rhoCoordinates m)) : l = n := by
  have hnl : n ≤ l := by
    by_contra h
    have hln : l < n := by omega
    have hsm : m < n + m - l := by omega
    have hs : 0 < n + m - l := by omega
    have hmem : ((((n + m - l : ℕ) : ℝ) - 1 / 2 : ℝ) : ℂ) ^ 2 ∈
        coordinateSquares lam + coordinateSquares (rhoCoordinates (n + m - l)) :=
      Multiset.mem_add.mpr (Or.inr (rho_square_mem (n + m - l) hs))
    rw [hchar] at hmem
    have hcast : (m : ℝ) < (n + m - l : ℕ) := by exact_mod_cast hsm
    have h0 : 0 ≤ (n + m - l : ℕ) - (1 / 2 : ℝ) := by
      have : (1 : ℝ) ≤ (n + m - l : ℕ) := by exact_mod_cast hs
      linarith
    have hnot := not_mem_rho_squares (s := m) (by linarith :
      (m : ℝ) - 1 / 2 < (n + m - l : ℕ) - (1 / 2 : ℝ)) h0
    have hbound := real_bound_of_square_mem ν ((m : ℝ) - 1 / 2)
      ((n + m - l : ℕ) - (1 / 2 : ℝ)) h0 hν
      ((Multiset.mem_add.mp hmem).resolve_right hnot)
    have hnm : (n : ℝ) ≤ m := by exact_mod_cast (by omega : n ≤ m)
    linarith
  have hln : l ≤ n := by
    by_contra h
    have hnl' : n < l := by omega
    have hlm : l < m := by omega
    have hsm : n + m - l < m := by omega
    have hm0 : 0 < m := by omega
    have hmem : ((((m : ℕ) : ℝ) - 1 / 2 : ℝ) : ℂ) ^ 2 ∈
        coordinateSquares ν + coordinateSquares (rhoCoordinates m) :=
      Multiset.mem_add.mpr (Or.inr (rho_square_mem m hm0))
    rw [← hchar] at hmem
    have hcast : (n + m - l : ℕ) < (m : ℝ) := by exact_mod_cast hsm
    have h0 : 0 ≤ (m : ℝ) - 1 / 2 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      linarith
    have hnot := not_mem_rho_squares (s := n + m - l) (by linarith :
      (n + m - l : ℕ) - (1 / 2 : ℝ) < (m : ℝ) - 1 / 2) h0
    have hbound := real_bound_of_square_mem lam ((l : ℝ) - 1 / 2)
      ((m : ℝ) - 1 / 2) h0 hlam
      ((Multiset.mem_add.mp hmem).resolve_right hnot)
    have hlm' : (l : ℝ) < m := by exact_mod_cast hlm
    linarith
  omega


open scoped BigOperators

/-- Every finite complex parameter admits an auxiliary rank above all its
real coordinates. No unitarity assertion is assumed. -/
theorem exists_auxiliary_rank_real_bound {n : ℕ} (ν : Fin n → ℂ) :
    ∃ m : ℕ, n + 2 ≤ m ∧
      ∀ i, (ν i).im = 0 → |(ν i).re| ≤ (m : ℝ) - 1 / 2 := by
  classical
  obtain ⟨k, hk⟩ := exists_nat_gt ((∑ i : Fin n, |(ν i).re|) + 1)
  refine ⟨n + 2 + k, by omega, ?_⟩
  intro i _
  have hi : |(ν i).re| ≤ ∑ j : Fin n, |(ν j).re| :=
    Finset.single_le_sum (fun j _ ↦ abs_nonneg ((ν j).re)) (Finset.mem_univ i)
  push_cast
  linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]


end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.theta_auxiliary_rank_eq_of_real_bound
#print axioms Langlands.RealCoveringGroups.exists_auxiliary_rank_real_bound
