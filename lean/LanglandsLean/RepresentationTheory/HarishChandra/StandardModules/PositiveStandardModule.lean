import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.LanglandsQuotient
import LanglandsLean.RepresentationTheory.HarishChandra.Integrals.PositiveConvergence
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.InducedSections
import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.TemperedSections

/-! # Standard modules for arbitrary irreducible tempered inducing representations

The weak inequality refers to the individual finite matrix coefficients
of the inducing representation. The scalar convergence hypothesis for
the positive chamber is a consequence of the rank one coordinate and
measure formulas in PositiveConvergence.
-/

open scoped TensorProduct Topology ENNReal ComplexConjugate

noncomputable section

open MeasureTheory LieAlgebra Filter
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups

open HarishChandra HarishChandra.Parabolic HarishChandra.PairInduction

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {H K p q l g E N : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E]
  [Nontrivial E] [MeasurableSpace N] [TopologicalSpace N] [Group N] [OpensMeasurableSpace N]
  {G R Z₀ S : Type*} [Group G] [TopologicalSpace R] [TopologicalSpace Z₀]
  [CompactSpace Z₀] [T2Space Z₀] [AddCommGroup S] [Module ℂ S]
  {L : Type*} [Group L] [Group R] [MeasurableSpace R] [MeasurableMul R]
  [OpensMeasurableSpace R] [CompactSpace R] [MeasurableSpace Z₀] [BorelSpace Z₀]
  {M U α X Y : Type*} [Group M] [One U] [MeasurableSpace U]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  (A : Splitting e q) (B : Splitting e p) (a : l)
  (ν : LieCharacter ℂ l) {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  (hτ : IsGKModule Q τ d) [(joint τ d).IsIrreducible]

set_option quotPrecheck false
local notation "I" => (Parabolic.induction A.r ν τ d P e.i A.j)
local notation "O" => (Parabolic.induction B.r ν τ d P e.i B.j)
local notation "X₊" => (joint (I).compact (I).differential)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4300000
local notation "D₋" => (Parabolic.induction A.r (dualCharacter ν) (dual τ) (dualLie hτ) P e.i A.j)
local notation "q₀" => (compact_evaluation P e.i A.j A.r ν τ d)
local notation "q₁" => (compact_evaluation P e.i A.j A.r (dualCharacter ν) (dual τ) (dualLie hτ))

local notation "Edual" => (finitePart τ.dual).toSubmodule

local notation "q₂" => (compact_evaluation P e.i B.j B.r ν τ d)
local notation "ρ₀" => ((halfTrace A.r (A.t a)).re)

/-- The long intertwiner is the irreducible Langlands quotient map.
The assumptions on the real group concern parabolic actions, Iwasawa
projections, Haar measures and estimates on individual coefficients.

Blueprint: unitary_shimura.positive_standard_module
-/
theorem positive_standard_module (ho : Opposite A B a)
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (hadm : Q.group.FiniteMultiplicities τ)
    (u₀ : R →* K) (hdense : P.group.Dense u₀)
    (p₀ : C(R, Z₀)) (hp₀ : Topology.IsQuotientMap p₀)
    (hu₀ : ∀ s t, p₀ s = p₀ t ↔ ∃ h, e.i h * u₀ t = u₀ s)
    (hc₀ : ∀ f, P.group.Regular f → Continuous (f ∘ u₀))
    (θ : K →* K) (he : ∀ k, θ (u₀ k) = u₀ k)
    (hh : ∀ h, ∃ h', θ (e.i h) = e.i h')
    (hθ : ∀ f, P.group.Regular f → P.group.Regular (fun k ↦ conj (f (θ k))))
    (κ : N → Z₀) (hκ : Topology.IsOpenEmbedding κ)
    (dk : Measure R) [IsProbabilityMeasure dk] [Measure.IsMulRightInvariant dk]
    (μ : Measure N) [Measure.IsOpenPosMeasure μ] [SigmaFinite μ]
    (w : N → ℝ≥0∞) (hw : Measurable w) (hf : ∀ᵐ n ∂μ, w n < ∞)
    (hm : dk.map p₀ = (μ.withDensity w).map κ)
    (ι : N →* G) (i : L →* G) (j : R →* G) (C₀ : ℝ → G) (c : ℝ → N → N)
    (ιE : E →ₗ[ℂ] S) (Λ : Edual →ₗ[ℂ] Module.Dual ℂ S)
    (hΛ : ∀ ξ x, Λ ξ (ιE x) = ξ.val x)
    {σ : Representation ℂ L S} {δ : Representation ℂ L (Module.Dual ℂ S)}
    (Δ : L → ℂ) (hd : ∀ y ξ x, δ y ξ (σ y x) = Δ y * ξ x)
    (hK : ∀ k l, p₀ k = p₀ l → ∃ y, j k = i y * j l ∧ Δ y = 1)
    (p' : G → L) (k : G → R) (hG : ∀ x, x = i (p' x) * j (k x))
    (hN : ∀ n, p₀ (k (ι n)) = κ n ∧ Δ (p' (ι n)) = ((w n).toReal : ℂ))
    (hI : ∀ y r, i y = j r → ∃ h, e.i h = u₀ r ∧
      (∀ x, σ y (ιE x) = ιE (τ h x)) ∧ ∀ ξ, δ y (Λ ξ) = Λ (dual τ h ξ))
    (hA : C₀ 0 = 1) (hχ : ∀ t, ∃ y, C₀ t = i y ∧
      ∀ x, σ y x = Complex.exp ((ν a + ρ₀) * t) • x)
    (ha₀ : ∀ t n, ι (c t n) * C₀ t = C₀ t * ι n)
    (ht₀ : ∀ n, Tendsto (fun t ↦ c t n) atTop (𝓝 1))
    (hc' : ∀ t, AEMeasurable (c t) μ)
    (hμ : ∀ t, μ.map (c t) = ENNReal.ofReal (Real.exp (2 * ρ₀ * t)) • μ)
    {P₀ : RootPairing α ℝ X Y} {b : P₀.Base} {J : Set α}
    {η : Y →ₗ[ℝ] ℝ} (hη : IsParabolicallyPositive P₀ b J η)
    (du : Measure U) [IsFiniteMeasure du] (act : U → N → N)
    (hact : Measurable (fun x : U × N ↦ act x.1 x.2))
    (hp : ∀ u, MeasurePreserving (act u) μ μ) (h1 : ∀ n, act 1 n = n)
    (m : N → M) (J₀ : U → M → ℝ) (Ξ : M → ℝ)
    (hs : ∀ x y, Ξ (y⁻¹ * x) = ∫ u, Real.exp (J₀ u x + J₀ u y) ∂du)
    (H₀ : N → b.support → ℝ) (hH : ∀ i, Measurable (fun n ↦ H₀ n i))
    (ρ : b.support → ℝ) (hρ : ∀ i, 0 < ρ i)
    (R₀ : N → ℝ) (a₀ : N → l)
    (hR : ∀ u n, ∑ i, ρ i * H₀ (act u n) i = R₀ n + J₀ u (m n))
    (hL : ∀ u n, ∑ i : b.support, η (P₀.coroot i) * H₀ (act u n) i = (ν (a₀ n)).re)
    (hc : ∀ t : ℝ, 0 ≤ t → ∀ n u i,
      H₀ (act u n) i ≤ H₀ (act u (c t n)) i ∧ H₀ (act u (c t n)) i ≤ 0)
    (hg : ∀ η' : Y →ₗ[ℝ] ℝ, IsParabolicallyPositive P₀ b J η' →
      Integrable (fun n ↦ Real.exp (∑ i : b.support, (ρ i + η' (P₀.coroot i)) * H₀ n i)) μ)
    (ℓ : M → ℝ) (hℓ : ∀ x, 0 ≤ ℓ x) (hsub : ∀ x y, ℓ (y⁻¹ * x) ≤ ℓ y + ℓ x)
    {b₀ : ℝ} (hb₀ : 0 ≤ b₀) (hlog : ∀ n, ℓ (m n) ≤ b₀ * (1 - (ν (a₀ n)).re))
    (π : Representation ℂ M S)
    (hσ : ∀ n x, σ (p' (ι n)) (ιE x) =
      Complex.exp (R₀ n + ν (a₀ n)) • π (m n) (ιE x))
    (hδ : ∀ n ξ s, δ (p' (ι n)) (Λ ξ) s =
      Complex.exp (R₀ n - ν (a₀ n)) * Λ ξ (π (m n)⁻¹ s))
    (hweak : ∀ x ξ, ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ y,
      ‖Λ ξ (π y (ιE x))‖ ≤ C * (1 + ℓ y)^d * Ξ y)
    (han : ∀ f, AnalyticAlong ((I).differential (e.b a))
      (fun v t r ↦ Λ (q₁ ((D₋).compact (u₀ r) f))
        (σ (p' (j r * C₀ t)) (ιE (q₀ ((I).compact (u₀ (k (j r * C₀ t))) v))))))
    (hcont : ∀ v f, Continuous (fun z : N × N ↦
      δ (p' (ι z.2)) (Λ (q₁ ((D₋).compact (u₀ (k (ι z.2))) f)))
        (σ (p' (ι z.1)) (ιE (q₀ ((I).compact (u₀ (k (ι z.1))) v)))))) :
    (∀ v (ξ : Edual), Integrable (fun n ↦ Λ ξ (σ (p' (ι n)) (ιE (q₀ ((I).compact (u₀ (k (ι n))) v))))) μ) ∧
    harishChandra P I ∧
    ∃ T : IntertwiningMap X₊ (O).obj.ρ,
      (∀ v (ξ : Edual), ξ.val (q₂ (T v)) = ∫ n,
          Λ ξ (σ (p' (ι n)) (ιE (q₀ ((I).compact (u₀ (k (ι n))) v)))) ∂μ) ∧
      (∀ T' : IntertwiningMap X₊ (O).obj.ρ,
        (∀ v (ξ : Edual), ξ.val (q₂ (T' v)) = ∫ n,
          Λ ξ (σ (p' (ι n)) (ιE (q₀ ((I).compact (u₀ (k (ι n))) v)))) ∂μ) → T' = T) ∧
      IsGreatest {S : Subrepresentation X₊ | S ≠ ⊤} (T.ker _ _) ∧
      (T.range _ _).toRepresentation.IsIrreducible ∧
      (∀ C : Subrepresentation X₊, C ≠ ⊤ →
        ∀ b : C.toRepresentation.IntertwiningMap (T.range _ _).toRepresentation, b = 0) ∧
      harishChandra P (GK.submodule (X := O) (T.range _ _)) ∧
      ∀ {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
        (π : Representation ℂ (FreeMonoid (K ⊕ g)) Z), π.IsIrreducible →
        ∀ q : IntertwiningMap X₊ π, Function.Surjective q →
          ∃! α : Representation.Equiv π (T.range _ _).toRepresentation,
            ∀ v, (α (q v)).val = T v := by

  obtain ⟨Φ, ⟨hΦ, evΦ⟩, _⟩ := Iwasawa.induced_sections i j p' k hG σ u₀
    (ρ := (I).compact) (ι := e.i) q₀ ιE (fun y r he ↦ by
      obtain ⟨x, hx, hy, _⟩ := hI y r he
      exact ⟨x, hx, hy⟩)
  obtain ⟨Ψ, ⟨hΨ, evΨ⟩, _⟩ := Iwasawa.induced_sections i j p' k hG δ u₀
    (ρ := (D₋).compact) (ι := e.i) q₁ Λ (fun y r he ↦ by
      obtain ⟨x, hx, _, hy⟩ := hI y r he
      exact ⟨x, hx, hy⟩)
  have han' (f) : AnalyticAlong ((I).differential (e.b a))
      (fun v ↦ translated_sections Φ Ψ j C₀ v f) := by
    change AnalyticAlong _ (fun v t r ↦ (Ψ f).val (j r) ((Φ v).val (j r * C₀ t)))
    simp only [hΨ, evΦ]
    exact han f
  have hcont' (v f) : Continuous (fun z : N × N ↦
      (Ψ f).val (ι z.2) ((Φ v).val (ι z.1))) := by
    simp only [evΨ, evΦ]
    exact hcont v f
  let z := fun n ↦ Complex.exp (R₀ n + ν (a₀ n))
  let z' := fun n ↦ Complex.exp (R₀ n - ν (a₀ n))
  have hz (n) : ‖z n‖ = Real.exp (R₀ n + (ν (a₀ n)).re) := by
    unfold z
    rw [Complex.norm_exp, Complex.add_re, Complex.ofReal_re]
  have hz' (n) : ‖z' n‖ = Real.exp (R₀ n - (ν (a₀ n)).re) := by
    unfold z'
    rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
  have hdom := Iwasawa.tempered_sections Φ Ψ j du μ act hact hp h1 m J₀ Ξ hs H₀ hH ρ
    (fun i : b.support ↦ η (P₀.coroot i)) hρ (fun i ↦ hη.simple i i.property)
    R₀ (fun n ↦ (ν (a₀ n)).re) hR hL c hc (fun t ht _ ↦ hg _ (hη.smul ht))
    ℓ hℓ hsub hb₀ hlog z z' hz hz' u₀ hc₀ (I).compatible.1 (D₋).compatible.1
    ι (fun n ↦ p' (ι n)) (fun n ↦ ⟨k (ι n), hG _⟩) ιE Λ (q₀).toLinearMap
    (q₁).toLinearMap hΦ hΨ π hσ hδ hweak
  have hlong := langlands_quotient A B a ν hτ ho hν hν₀ hadm u₀ hdense p₀ hp₀ hu₀ hc₀
    θ he hh hθ κ hκ dk μ w hw hf hm ι i j C₀ c ιE Λ hΛ Δ hd hK
    (fun n ↦ ⟨_, _, (hN n).1, hG _, (hN n).2⟩) Φ Ψ hΦ hΨ hA hχ
    ha₀ ht₀ hc' hμ han' hcont' hdom
  simpa only [evΦ] using hlong

end Langlands.RealCoveringGroups
