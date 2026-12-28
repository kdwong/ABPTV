import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.RankOneConstruction

/-! # Factorization at a single argument and a single test -/

noncomputable section

open RootPairing TauCeti MeasureTheory Representation

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {D G Λ : Type*} [Monoid D] [Group G] [MeasurableSpace G]
  [MeasurableMul₂ G] [MeasurableSingletonClass G]

omit [MeasurableSingletonClass G] in
private theorem step {α β γ : Measure G} [SFinite α] [SFinite β]
    (hm : (β.prod α).map (fun p : G × G ↦ p.2 * p.1) = γ)
    (f g : G → ℂ) (x : G)
    (h : ∀ z, Integrable (fun a ↦ f (a*z)) α → g z = ∫ a, f (a*z) ∂α)
    (hi : Integrable (fun z ↦ f (z*x)) γ) :
    (∫ b, g (b*x) ∂β) = ∫ z, f (z*x) ∂γ := by
  let m := fun p : G × G ↦ p.2 * p.1
  have hmeas : Measurable m := measurable_snd.mul measurable_fst
  rw [← hm] at hi ⊢
  have hp : Integrable (fun p ↦ f (m p * x)) (β.prod α) := hi.comp_measurable hmeas
  rw [integral_map hmeas.aemeasurable hi.aestronglyMeasurable, integral_prod _ hp]
  refine integral_congr_ae ?_
  filter_upwards [hp.prod_right_ae] with b hb
  change (g (b * x)) = ∫ a, f (a*b*x) ∂α
  change Integrable (fun a ↦ f (a*b*x)) α at hb
  simp only [mul_assoc] at hb ⊢
  exact h _ hb

section Parabolics

variable {I : Type*} {V : I → Type*} [∀ w, AddCommGroup (V w)] [∀ w, Module ℂ (V w)]
  {π : ∀ w, Representation ℂ D (V w)}

/-- Only the integrability of the final scalar integral at the specified
point is needed, even for arbitrarily long strings.

Blueprint: unitary_shimura.pointwise_product
-/
theorem string_at (A : ∀ u v, (π u).IntertwiningMap (π v)) (P : ℕ → I)
    (F : ∀ u, V u → G → Λ → ℂ) (μ : I → I → Measure G) [∀ u v, SFinite (μ u v)]
    (h₁ : μ (P 0) (P 0) = Measure.dirac 1) (n : ℕ)
    (ha : ∀ i < n, ∀ w x l, F (P (i+1)) (A (P i) (P (i+1)) w) x l =
      ∫ y, F (P i) w (y*x) l ∂(μ (P i) (P (i+1))))
    (hm : ∀ i < n,
      ((μ (P i) (P (i+1))).prod (μ (P 0) (P i))).map (fun p : G × G ↦ p.2 * p.1)
        = μ (P 0) (P (i+1)))
    (v : V (P 0)) (l : Λ) (x : G)
    (hc : Integrable (fun y ↦ F (P 0) v (y*x) l) (μ (P 0) (P n))) :
    F (P n) (string A P n v) x l = ∫ y, F (P 0) v (y*x) l ∂(μ (P 0) (P n)) := by
  induction n generalizing x with
  | zero =>
    rw [h₁, integral_dirac, one_mul]
    rfl
  | succ n ih =>
    rw [string, IntertwiningMap.comp_apply, ha n (Nat.lt_succ_self n)]
    exact step (hm n (Nat.lt_succ_self n)) (fun z ↦ F (P 0) v z l)
      (fun z ↦ F (P n) (string A P n v) z l) x
      (ih (fun i hi ↦ ha i (Nat.lt_succ_of_lt hi)) (fun i hi ↦ hm i (Nat.lt_succ_of_lt hi))) hc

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
  (S : Set ι)
  (ha : ∀ (u : P.weylGroup) (i : b.support), b.IsPos (P.weylGroupToPerm u⁻¹ i) →
    P.weylGroupToPerm u⁻¹ i ∈ S →
    let w := RootPairing.weylGroup.ofIdx P i * u
    ∀ v x f, F w (A u w v) x f = ∫ y, F u v (y*x) f ∂(μ u w))
  (hm : ∀ (u : P.weylGroup) (i : b.support), b.IsPos (P.weylGroupToPerm u⁻¹ i) →
    P.weylGroupToPerm u⁻¹ i ∈ S →
    let w := RootPairing.weylGroup.ofIdx P i * u
    ((μ u w).prod (μ 1 u)).map (fun p : G × G ↦ p.2 * p.1) = μ 1 w)

include h₁ ha hm

/-- The terminal scalar integral suffices in a reduced Weyl expression.

Blueprint: unitary_shimura.pointwise_product
-/
theorem word_at (l : List b.support)
    (hl : (inversions P b (wordProd P b l)).ncard = l.length)
    (hS : ∀ f ∈ reducedWeylFactors P b l, f.2 ∈ S)
    (v : V 1) (f : Λ) (x : G)
    (hc : Integrable (fun y ↦ F 1 v (y*x) f) (μ 1 (wordProd P b l))) :
    F (wordProd P b l) (word P b A l v) x f = ∫ y, F 1 v (y*x) f ∂(μ 1 (wordProd P b l)) := by
  induction l generalizing x with
  | nil =>
    change F 1 v x f = ∫ y, F 1 v (y*x) f ∂(μ 1 1)
    rw [h₁, integral_dirac, one_mul]
  | cons i l ih =>
    obtain ⟨ht, hp⟩ := reduced_cons_tail_and_positive P b i l hl
    rw [reducedWeylFactors] at hS
    have ht' := hS _ (List.mem_cons_self ..)
    rw [word, IntertwiningMap.comp_apply, wordProd_cons, ha _ i hp ht']
    exact step (hm _ i hp ht') (fun z ↦ F 1 v z f)
      (fun z ↦ F (wordProd P b l) (word P b A l v) z f) x
      (ih ht (fun a ha ↦ hS a (List.mem_cons_of_mem _ ha))) hc

end Langlands.RealCoveringGroups.StandardIntegral
