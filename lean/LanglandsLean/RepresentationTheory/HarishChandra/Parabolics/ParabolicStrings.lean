import LanglandsLean.RepresentationTheory.HarishChandra.Integrals.ParabolicIntegrals
import Mathlib.Data.Finset.Card

/-! # Minimal strings of parabolics with a common Levi -/

noncomputable section

open MeasureTheory Representation

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {R : Type*} [DecidableEq R]

/-- A string adding at most one wall at a time and of minimal length
crosses each separating wall exactly once.

Blueprint: unitary_shimura.parabolic_strings
-/
theorem nested_of_minimal (S : ℕ → Finset R) (n : ℕ) (h₀ : S 0 = ∅)
    (hs : ∀ i < n, (S (i + 1) \ S i).card ≤ 1) (hl : (S n).card = n) :
    (∀ i ≤ n, (S i).card = i) ∧ ∀ i < n, S i ⊆ S (i + 1) := by
  have hk (i : ℕ) (hi : i < n) : (S (i + 1)).card ≤ (S i).card + 1 := by
    have hi' := Finset.card_le_card (Finset.inter_subset_right : S (i + 1) ∩ S i ⊆ S i)
    have := Finset.card_sdiff_add_card_inter (S (i + 1)) (S i)
    have := hs i hi
    omega
  have hu (i : ℕ) (hi : i ≤ n) : (S i).card ≤ i := by
    induction i with
    | zero => simp [h₀]
    | succ i ih => exact (hk i hi).trans (Nat.succ_le_succ (ih (Nat.le_of_succ_le hi)))
  have he (i : ℕ) (hi : i ≤ n) : (S i).card = i := by
    induction hi using Nat.decreasingInduction with
    | self => exact hl
    | of_succ i hi ih =>
      have := hk i hi
      have := hu i hi.le
      omega
  refine ⟨he, fun i hi ↦ ?_⟩
  have heq : S (i + 1) ∩ S i = S i := by
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_right
    have := Finset.card_sdiff_add_card_inter (S (i + 1)) (S i)
    have := hs i hi
    rw [he i hi.le]
    have := he (i + 1) hi
    omega
  exact heq.symm.subset.trans Finset.inter_subset_left

variable {I D G Λ : Type*} [Monoid D] [Group G] [MeasurableSpace G]
  [MeasurableMul₂ G] [MeasurableSingletonClass G]
  {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {π : ∀ i, Representation ℂ D (V i)}
  (A : ∀ i j, (π i).IntertwiningMap (π j)) (P : ℕ → I)

/-- Ordered product from the initial parabolic to the nth one.

Blueprint: unitary_shimura.parabolic_strings
-/
def string : ∀ n : ℕ, (π (P 0)).IntertwiningMap (π (P n))
  | 0 => IntertwiningMap.id _
  | n + 1 => (A (P n) (P (n + 1))).comp (string n)

/-- Factorization along a minimal string. The index set consists of
parabolics with fixed Levi, without any Weyl group assumption.

Blueprint: unitary_shimura.parabolic_strings
-/
theorem minimal_string (C : I → Finset R) (F : ∀ i, V i → G → Λ → ℂ)
    (μ : I → I → Measure G) [∀ i j, SFinite (μ i j)]
    (hi : ∀ i, Function.Injective (F i))
    (ha : ∀ i j, C i ⊆ C j → StandardIntegral (F i) (F j) (μ i j) (A i j))
    (hm : ∀ i j, C i ⊆ C j →
      ((μ i j).prod (μ (P 0) i)).map (fun p : G × G ↦ p.2 * p.1) = μ (P 0) j)
    (h₁ : μ (P 0) (P 0) = Measure.dirac 1)
    (n : ℕ) (h₀ : C (P 0) = ∅)
    (hs : ∀ i < n, (C (P (i + 1)) \ C (P i)).card ≤ 1) (hl : (C (P n)).card = n) :
    A (P 0) (P n) = string A P n := by
  have hn := nested_of_minimal (fun i ↦ C (P i)) n h₀ hs hl
  have he (i : ℕ) : C (P 0) ⊆ C (P i) := by simp [h₀]
  induction n with
  | zero =>
    have h := ha _ _ (he 0)
    rw [h₁] at h
    exact identity h (hi _)
  | succ n ih =>
    have hp := hn.2 n (Nat.lt_succ_self n)
    have eq := ih (fun i h ↦ hs i (Nat.lt_succ_of_lt h)) (hn.1 n (Nat.le_succ n))
      ⟨fun i h ↦ hn.1 i (Nat.le.step h), fun i h ↦ hn.2 i (Nat.lt_succ_of_lt h)⟩
    rw [string, ← eq]
    exact comp (ha _ _ (he n)) (ha _ _ hp) (ha _ _ (he _)) (hi _) (hm _ _ hp)

end Langlands.RealCoveringGroups.StandardIntegral
