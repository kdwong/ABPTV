import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.PointwiseProduct
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.PositiveParameter

/-! # The image operator and its factorization -/

noncomputable section

open RootPairing TauCeti MeasureTheory Representation

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {D G Λ : Type*} [Monoid D] [Group G] [MeasurableSpace G]
  [MeasurableMul₂ G] [MeasurableSingletonClass G]

variable {N X₀ Y₀ : Type*} [MeasurableSpace N]
  [AddCommGroup X₀] [Module ℂ X₀] [AddCommGroup Y₀] [Module ℂ Y₀]
  {π₀ : Representation ℂ D X₀} {π₁ : Representation ℂ D Y₀}
  {T : π₀.IntertwiningMap π₁} {ν : Measure N} {j : N → G}
  (hj : MeasurableEmbedding j) (φ : X₀ → N → Λ → ℂ) (q : Y₀ → Λ → ℂ)
  (hi : ∀ v f, Integrable (fun n ↦ φ v n f) ν)
  (hu : ∀ C : π₀.IntertwiningMap π₁, (∀ v f, q (C v) f = ∫ n, φ v n f ∂ν) → C = T)

include hj hi hu

section Comparison

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ D V} {τ : Representation ℂ D W}

omit [MeasurableMul₂ G] [MeasurableSingletonClass G] in
/-- Identify a product in a possibly different realization by testing at the
identity. This uses only the scalar convergence and uniqueness statements
in the theorem on the Langlands quotient.

Blueprint: unitary_shimura.long_factorization
-/
theorem eq_of_identity (A : π.IntertwiningMap τ) (a : π₀.IntertwiningMap π)
    (b : τ.IntertwiningMap π₁) (F : V → G → Λ → ℂ) (H : W → G → Λ → ℂ)
    {μ : Measure G} (hm : μ = ν.map j)
    (hF : ∀ v n f, F (a v) (j n) f = φ v n f) (hH : ∀ w f, H w 1 f = q (b w) f)
    (h : ∀ v f, Integrable (fun y ↦ F v (y*1) f) μ →
      H (A v) 1 f = ∫ y, F v (y*1) f ∂μ) :
    T = (b.comp A).comp a := by
  subst μ
  symm
  apply hu
  intro v f
  change q (b (A (a v))) f = _
  have h₀ : Integrable (fun y ↦ F (a v) (y*1) f) (ν.map j) :=
    hj.integrable_map_iff.mpr (by simpa only [Function.comp_def, mul_one, hF] using hi v f)
  rw [← hH, h _ _ h₀, hj.integral_map]
  simp only [mul_one, hF]

end Comparison

section Parabolics

variable {I : Type*} {V : I → Type*} [∀ w, AddCommGroup (V w)] [∀ w, Module ℂ (V w)]
  {π : ∀ w, Representation ℂ D (V w)}

/-- The long integral is the product along any such parabolic string.

Blueprint: unitary_shimura.long_factorization
-/
theorem long_string (A : ∀ u v, (π u).IntertwiningMap (π v)) (P : ℕ → I)
    (F : ∀ u, V u → G → Λ → ℂ) (μ : I → I → Measure G) [∀ u v, SFinite (μ u v)]
    (h₁ : μ (P 0) (P 0) = Measure.dirac 1) (n : ℕ)
    (ha : ∀ i < n, ∀ w x l, F (P (i+1)) (A (P i) (P (i+1)) w) x l =
      ∫ y, F (P i) w (y*x) l ∂(μ (P i) (P (i+1))))
    (hm : ∀ i < n,
      ((μ (P i) (P (i+1))).prod (μ (P 0) (P i))).map (fun p : G × G ↦ p.2 * p.1)
        = μ (P 0) (P (i+1)))
    (a : π₀.IntertwiningMap (π (P 0))) (b : (π (P n)).IntertwiningMap π₁)
    (hν : μ (P 0) (P n) = ν.map j)
    (hF : ∀ v y f, F (P 0) (a v) (j y) f = φ v y f)
    (hH : ∀ w f, F (P n) w 1 f = q (b w) f) :
    T = (b.comp (string A P n)).comp a :=
  eq_of_identity hj φ q hi hu _ a b _ _ hν hF hH
    (fun v f ↦ string_at A P F μ h₁ n ha hm v f 1)

end Parabolics

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
  {V : P.weylGroup → Type*} [∀ w, AddCommGroup (V w)] [∀ w, Module ℂ (V w)]
  {π : ∀ w, Representation ℂ D (V w)}
  [P.flip.IsReduced] {J : Set ι} {η : Y →ₗ[ℝ] ℝ}
  (A : ∀ u v, (π u).IntertwiningMap (π v))
  (F : ∀ w, V w → G → Λ → ℂ) (μ : P.weylGroup → P.weylGroup → Measure G)
  [∀ u v, SFinite (μ u v)]
  (h₁ : μ 1 1 = Measure.dirac 1)
  (ha : ∀ (u : P.weylGroup) (i : b.support), b.IsPos (P.weylGroupToPerm u⁻¹ i) →
    0 < η (P.coroot (P.weylGroupToPerm u⁻¹ i)) →
    let w := RootPairing.weylGroup.ofIdx P i * u
    ∀ v x f, F w (A u w v) x f = ∫ y, F u v (y*x) f ∂(μ u w))
  (hm : ∀ (u : P.weylGroup) (i : b.support), b.IsPos (P.weylGroupToPerm u⁻¹ i) →
    0 < η (P.coroot (P.weylGroupToPerm u⁻¹ i)) →
    let w := RootPairing.weylGroup.ofIdx P i * u
    ((μ u w).prod (μ 1 u)).map (fun p : G × G ↦ p.2 * p.1) = μ 1 w)

include h₁ ha hm

/-- Every reduced expression with inversions outside the Levi yields
the same operator. The adjacent identities need only hold for positive
transformed parameters.

Blueprint: unitary_shimura.long_factorization
-/
theorem long_word (hη : IsParabolicallyPositive P b J η)
    (l : List b.support) (hl : (inversions P b (wordProd P b l)).ncard = l.length)
    (hout : ∀ i ∈ inversions P b (wordProd P b l),
      P.coroot i ∉ Submodule.span ℝ (P.coroot '' J))
    (a : π₀.IntertwiningMap (π 1)) (d : (π (wordProd P b l)).IntertwiningMap π₁)
    (hν : μ 1 (wordProd P b l) = ν.map j)
    (hF : ∀ v y f, F 1 (a v) (j y) f = φ v y f)
    (hH : ∀ w f, F (wordProd P b l) w 1 f = q (d w) f) :
    T = (d.comp (word P b A l)).comp a :=
  eq_of_identity hj φ q hi hu _ a d _ _ hν hF hH
    (fun v f ↦ word_at P b A F μ h₁ {i | 0 < η (P.coroot i)} ha hm l hl
      (hη.factor l hl hout) v f 1)

end Langlands.RealCoveringGroups.StandardIntegral
