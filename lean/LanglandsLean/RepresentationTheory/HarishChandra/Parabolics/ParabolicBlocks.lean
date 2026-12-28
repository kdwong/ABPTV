import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.BlockInversions
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicStrings

/-! # Weyl group products with parabolics at the block endpoints -/

noncomputable section

open RootPairing TauCeti Representation MeasureTheory

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {I D H : Type*} [Monoid D]
  {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {π : ∀ i, Representation ℂ D (V i)}
  (A : ∀ i j, (π i).IntertwiningMap (π j)) (C : I → Finset H)
  (h₁ : ∀ i, A i i = IntertwiningMap.id _)
  (h : ∀ i j k, C i ⊆ C j → C j ⊆ C k → A i k = (A j k).comp (A i j))

include h₁ h in
/-- The identity and the increasing triple formula suffice for a string
with arbitrary intermediate blocks.

Blueprint: unitary_shimura.parabolic_blocks
-/
theorem increasing_string (Q : ℕ → I) (n : ℕ)
    (hs : ∀ i < n, C (Q i) ⊆ C (Q (i+1))) :
    A (Q 0) (Q n) = string A Q n := by
  have hu (m : ℕ) (hm : m ≤ n) : C (Q 0) ⊆ C (Q m) := by
    induction m with
    | zero => exact Finset.Subset.refl _
    | succ m ih => exact (ih (Nat.le_of_succ_le hm)).trans (hs _ hm)
  induction n with
  | zero => exact h₁ _
  | succ n ih =>
    have hn : n ≤ n+1 := Nat.le_succ n
    rw [string,h _ _ _ (hu n hn) (hs n (Nat.lt_succ_self n))]
    rw [ih (fun i hi ↦ hs _ (Nat.lt_succ_of_lt hi)) (fun m hm ↦ hu m (hm.trans hn))]

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
  (α : H → ι) (w v : ℕ → P.weylGroup) (Q : ℕ → I)
  (h₀ : w 0 = 1) (n : ℕ) (hm : ∀ i < n, w (i+1) = v i * w i)
  (hl : (inversions P b (w n)).ncard =
    ∑ i ∈ Finset.range n, (inversions P b (v i)).ncard)
  (hw : ∀ i ≤ n, ∀ t, t ∈ C (Q i) ↔ α t ∈ inversions P b (w i))

include h₀ hm hl hw

include h₁ h in
/-- Only the partial products at block boundaries require realizations.

Blueprint: unitary_shimura.parabolic_blocks
-/
theorem block_string : A (Q 0) (Q n) = string A Q n := by
  refine increasing_string A C h₁ h Q n (fun i hi t ht ↦ ?_)
  exact (hw _ hi t).mpr (block_inversions P b w v h₀ n hm hl i hi ((hw _ hi.le t).mp ht))

/-- The convergent integral formula for arbitrary admissible blocks of
a length-additive expression.

Blueprint: unitary_shimura.parabolic_blocks
-/
theorem integral_blocks {G Λ : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableSingletonClass G]
    (F : ∀ i, V i → G → Λ → ℂ) (μ : I → I → Measure G) [∀ i j, SFinite (μ i j)]
    (hi : ∀ i, Function.Injective (F i))
    (ha : ∀ i j, C i ⊆ C j → StandardIntegral (F i) (F j) (μ i j) (A i j))
    (hid : ∀ i, μ i i = Measure.dirac 1)
    (hmul : ∀ i j k, C i ⊆ C j → C j ⊆ C k →
      ((μ j k).prod (μ i j)).map (fun p : G × G ↦ p.2 * p.1) = μ i k) :
    A (Q 0) (Q n) = string A Q n := by
  refine block_string A C ?_ ?_ P b α w v Q h₀ n hm hl hw
  · intro i
    have ht := ha i i (Finset.Subset.refl _)
    rw [hid] at ht
    exact identity ht (hi i)
  · intro i j k hij hjk
    exact comp (ha i j hij) (ha j k hjk) (ha i k (hij.trans hjk)) (hi k) (hmul _ _ _ hij hjk)

end Langlands.RealCoveringGroups.StandardIntegral
