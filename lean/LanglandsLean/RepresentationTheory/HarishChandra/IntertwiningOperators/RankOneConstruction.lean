import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicStrings
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardFactorization

/-! # Construction of standard intertwiners from adjacent intertwiners -/

noncomputable section

open RootPairing TauCeti MeasureTheory Representation

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {D G Λ : Type*} [Monoid D] [Group G] [MeasurableSpace G]
  [MeasurableMul₂ G] [MeasurableSingletonClass G]

section Parabolics

variable {I : Type*} {V : I → Type*} [∀ w, AddCommGroup (V w)] [∀ w, Module ℂ (V w)]
  {π : ∀ w, Representation ℂ D (V w)}

/-- Construct the direct integral from the adjacent integrals along a string.
The measures encode the multiplication of the integration subgroups.

Blueprint: unitary_shimura.rank_one_construction
-/
theorem string_integral (A : ∀ u v, (π u).IntertwiningMap (π v)) (P : ℕ → I)
    (F : ∀ u, V u → G → Λ → ℂ) (μ : I → I → Measure G) [∀ u v, SFinite (μ u v)]
    (h₁ : μ (P 0) (P 0) = Measure.dirac 1) (n : ℕ)
    (ha : ∀ i < n, StandardIntegral (F (P i)) (F (P (i+1)))
      (μ (P i) (P (i+1))) (A (P i) (P (i+1))))
    (hc : ∀ i ≤ n, ∀ v x l, Integrable (fun y ↦ F (P 0) v (y * x) l) (μ (P 0) (P i)))
    (hm : ∀ i < n,
      ((μ (P i) (P (i+1))).prod (μ (P 0) (P i))).map (fun p : G × G ↦ p.2 * p.1)
        = μ (P 0) (P (i+1))) :
    StandardIntegral (F (P 0)) (F (P n)) (μ (P 0) (P n)) (string A P n) := by
  induction n with
  | zero =>
    intro v x l
    refine ⟨hc 0 le_rfl v x l, ?_⟩
    rw [h₁, integral_dirac, one_mul]
    rfl
  | succ n ih =>
    exact of_comp (ih (fun i hi ↦ ha i (Nat.lt_succ_of_lt hi))
        (fun i hi ↦ hc i hi.step) (fun i hi ↦ hm i (Nat.lt_succ_of_lt hi)))
      (ha n (Nat.lt_succ_self n)) (hc _ le_rfl) (hm n (Nat.lt_succ_self n))

end Parabolics

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
  {V : P.weylGroup → Type*} [∀ w, AddCommGroup (V w)] [∀ w, Module ℂ (V w)]
  {π : ∀ w, Representation ℂ D (V w)}
  (A : ∀ u v, (π u).IntertwiningMap (π v))
  (F : ∀ w, V w → G → Λ → ℂ) (μ : P.weylGroup → P.weylGroup → Measure G)
  [∀ u v, SFinite (μ u v)]
  (h₁ : μ 1 1 = Measure.dirac 1)
  (ha : ∀ (u : P.weylGroup) (i : b.support), b.IsPos (P.weylGroupToPerm u⁻¹ i) →
    let v := RootPairing.weylGroup.ofIdx P i * u
    StandardIntegral (F u) (F v) (μ u v) (A u v))
  (hc : ∀ u v x l, Integrable (fun y ↦ F 1 v (y * x) l) (μ 1 u))
  (hm : ∀ (u : P.weylGroup) (i : b.support), b.IsPos (P.weylGroupToPerm u⁻¹ i) →
    let v := RootPairing.weylGroup.ofIdx P i * u
    ((μ u v).prod (μ 1 u)).map (fun p : G × G ↦ p.2 * p.1) = μ 1 v)

include h₁ ha hc hm

/-- The reduced product realizes the direct integral. Only simple factors
are required to be given as operators satisfying an integral formula.

Blueprint: unitary_shimura.rank_one_construction
-/
theorem word_integral (l : List b.support)
    (hl : (inversions P b (wordProd P b l)).ncard = l.length) :
    StandardIntegral (F 1) (F (wordProd P b l)) (μ 1 (wordProd P b l)) (word P b A l) := by
  induction l with
  | nil =>
    intro v x f
    refine ⟨hc _ v x f, ?_⟩
    change F 1 v x f = ∫ y, F 1 v (y * x) f ∂(μ 1 1)
    rw [h₁, integral_dirac, one_mul]
  | cons i l ih =>
    obtain ⟨ht, hp⟩ := reduced_cons_tail_and_positive P b i l hl
    rw [word, wordProd_cons]
    exact of_comp (ih ht) (ha _ i hp) (hc _) (hm _ i hp)

/-- Existence and uniqueness of every direct operator, with no
non-simple integral operator assumed in the hypotheses.

Blueprint: unitary_shimura.rank_one_construction
-/
theorem of_simple (w : P.weylGroup) (hi : Function.Injective (F w)) :
    ∃! T : (π 1).IntertwiningMap (π w), StandardIntegral (F 1) (F w) (μ 1 w) T := by
  obtain ⟨l, rfl, hl⟩ := exists_word_length_eq_inversion_count P b w
  have h := word_integral P b A F μ h₁ ha hc hm l hl.symm
  exact ⟨_, h, fun _ hh ↦ unique hh h hi⟩

end Langlands.RealCoveringGroups.StandardIntegral
