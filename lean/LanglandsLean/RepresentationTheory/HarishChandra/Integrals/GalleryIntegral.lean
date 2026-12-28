import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.MinimalGalleries
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.RankOneConstruction
import LanglandsLean.RepresentationTheory.HarishChandra.Integrals.InducedIntegral

/-! # The direct operator for an arbitrary chamber -/

noncomputable section

open MeasureTheory Representation

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι I D G Λ : Type*} [Fintype ι] [DecidableEq ι] [Monoid D]
  [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableSingletonClass G]
  {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {π : ∀ i, Representation ℂ D (V i)}
  (S : I → Finset ι) (a : I) (h₀ : S a = ∅)
  (F : ∀ i, V i → G → Λ → ℂ) (μ : I → I → Measure G) [∀ i j, SFinite (μ i j)]
  (h₁ : μ a a = Measure.dirac 1)
  (hm : ∀ i j, S i ⊆ S j → (S j \ S i).card = 1 →
    ((μ i j).prod (μ a i)).map (fun p : G × G ↦ p.2 * p.1) = μ a j)
  (hc : ∀ i v x l, Integrable (fun y ↦ F a v (y * x) l) (μ a i))

include h₀ h₁ hm hc

omit [Fintype ι] in
/-- Every minimal gallery of adjacent intertwiners gives the direct integral.

Blueprint: unitary_shimura.gallery_integral
-/
theorem gallery_integral (A : ∀ i j, (π i).IntertwiningMap (π j))
    (hA : ∀ i j, S i ⊆ S j → (S j \ S i).card = 1 →
      StandardIntegral (F i) (F j) (μ i j) (A i j))
    (P : ℕ → I) (ha : P 0 = a) (n : ℕ)
    (hs : ∀ i < n, (S (P (i+1)) \ S (P i)).card ≤ 1) (hl : (S (P n)).card = n) :
    StandardIntegral (F (P 0)) (F (P n)) (μ (P 0) (P n)) (string A P n) := by
  subst a
  obtain ⟨he, h⟩ := nested_of_minimal (fun j ↦ S (P j)) n h₀ hs hl
  have hd (j : ℕ) (hj : j < n) : (S (P (j+1)) \ S (P j)).card = 1 := by
    rw [Finset.card_sdiff_of_subset (h j hj), he _ hj, he _ hj.le]
    omega
  exact string_integral A P F μ h₁ n (fun i hi ↦ hA _ _ (h i hi) (hd i hi))
    (fun _ _ ↦ hc _) (fun i hi ↦ hm _ _ (h i hi) (hd i hi))

/-- Construct a unique direct operator from the existence of adjacent
integral intertwiners on a full real chamber arrangement.

Blueprint: unitary_shimura.gallery_integral
-/
theorem of_adjacent {X : Type*} [AddCommGroup X] [Module ℝ X]
    (α : ι → Module.Dual ℝ X) (hα : Function.Injective α)
    (p : X) (hp : ∀ i, α i p = 1) (hi : Function.Injective S)
    (hx : ∀ b, ∃ x, (∀ i, α i x ≠ 0) ∧ (∀ i, i ∈ S b ↔ α i x < 0))
    (hy : ∀ x, (∀ i, α i x ≠ 0) → ∃ b, ∀ i, i ∈ S b ↔ α i x < 0)
    (hA : ∀ i j, S i ⊆ S j → (S j \ S i).card = 1 →
      ∃ T : (π i).IntertwiningMap (π j), StandardIntegral (F i) (F j) (μ i j) T)
    (b : I) (hb : Function.Injective (F b)) :
    ∃! T : (π a).IntertwiningMap (π b), StandardIntegral (F a) (F b) (μ a b) T := by
  classical
  have he (i j : I) : ∃ T : (π i).IntertwiningMap (π j), S i ⊆ S j →
      (S j \ S i).card = 1 → StandardIntegral (F i) (F j) (μ i j) T := by
    by_cases h : S i ⊆ S j ∧ (S j \ S i).card = 1
    · obtain ⟨T, hT⟩ := hA i j h.1 h.2
      exact ⟨T, fun _ _ ↦ hT⟩
    · exact ⟨0, fun h₁ h₂ ↦ (h ⟨h₁, h₂⟩).elim⟩
  choose A ha using he
  obtain ⟨P, hP, hQ, hs⟩ := minimal_gallery α hα p hp S hi hx hy a h₀ b
  have hT := gallery_integral S a h₀ F μ h₁ hm hc A ha P hP (S b).card
    (fun j hj ↦ (hs j hj).2.le) (by rw [hQ])
  have hu : ∃ T : (π a).IntertwiningMap (π b), StandardIntegral (F a) (F b) (μ a b) T := by
    generalize hg : (S b).card = n at hQ hT
    rw [← hP, ← hQ]
    exact ⟨_, hT⟩
  obtain ⟨T, ht⟩ := hu
  exact ⟨T, ht, fun T' ht' ↦ unique ht' ht hb⟩

end Langlands.RealCoveringGroups.StandardIntegral
