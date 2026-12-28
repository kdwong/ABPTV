import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.StandardSections
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.DualSections
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicCharacters
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.OppositeDecomposition

/-! # The image of the long intertwining operator for opposite parabolics

The parameter may vary over the domain of the stated integral estimates.
The inducing representation need only be irreducible and admissible.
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
local notation "M" => (joint τ (action B.r ν d))
local notation "J" => (inclusion e.i B.j)
local notation "F" => (finitePart (I).compact.dual).toSubmodule
local notation "Xdual" => (joint (dual (I).compact) (dualLie (I).compatible))

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3100000
local notation "D₋" => (Parabolic.induction A.r (dualCharacter ν) (dual τ) (dualLie hτ) P e.i A.j)
local notation "q₀" => (compact_evaluation P e.i A.j A.r ν τ d)
local notation "q₁" => (compact_evaluation P e.i A.j A.r (dualCharacter ν) (dual τ) (dualLie hτ))

local notation "Edual" => (finitePart τ.dual).toSubmodule

local notation "q₂" => (compact_evaluation P e.i B.j B.r ν τ d)
local notation "ρ₀" => ((halfTrace A.r (A.t a)).re)

/-- For opposite parabolics the real estimates for sections imply that the
long integral is defined on every vector of the normalized pair module.
It realizes the unique irreducible quotient.

Blueprint: unitary_shimura.langlands_quotient
-/
theorem langlands_quotient (ho : Opposite A B a)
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
    (μ : Measure N) [Measure.IsOpenPosMeasure μ]
    (w : N → ℝ≥0∞) (hw : Measurable w) (hf : ∀ᵐ n ∂μ, w n < ∞)
    (hm : dk.map p₀ = (μ.withDensity w).map κ)
    (ι : N →* G) (i : L →* G) (j : R →* G) (C₀ : ℝ → G) (c : ℝ → N → N)
    (ιE : E →ₗ[ℂ] S) (Λ : Edual →ₗ[ℂ] Module.Dual ℂ S)
    (hΛ : ∀ ξ x, Λ ξ (ιE x) = ξ.val x)
    {σ : Representation ℂ L S} {δ : Representation ℂ L (Module.Dual ℂ S)}
    (Δ : L → ℂ) (hd : ∀ y ξ x, δ y ξ (σ y x) = Δ y * ξ x)
    (hK : ∀ k l, p₀ k = p₀ l → ∃ y, j k = i y * j l ∧ Δ y = 1)
    (hN : ∀ n, ∃ k y, p₀ k = κ n ∧ ι n = i y * j k ∧ Δ y = ((w n).toReal : ℂ))
    (Φ : (I).obj →ₗ[ℂ] Representation.coindV i σ)
    (Ψ : (D₋).obj →ₗ[ℂ] Representation.coindV i δ)
    (hΦ : ∀ v k, (Φ v).val (j k) = ιE (q₀ ((I).compact (u₀ k) v)))
    (hΨ : ∀ f k, (Ψ f).val (j k) = Λ (q₁ ((D₋).compact (u₀ k) f)))
    (hA : C₀ 0 = 1) (hχ : ∀ t, ∃ y, C₀ t = i y ∧
      ∀ x, σ y x = Complex.exp ((ν a + ρ₀) * t) • x)
    (ha₀ : ∀ t n, ι (c t n) * C₀ t = C₀ t * ι n)
    (ht₀ : ∀ n, Tendsto (fun t ↦ c t n) atTop (𝓝 1))
    (hc' : ∀ t, AEMeasurable (c t) μ)
    (hμ : ∀ t, μ.map (c t) = ENNReal.ofReal (Real.exp (2 * ρ₀ * t)) • μ)
    (han : ∀ f, AnalyticAlong ((I).differential (e.b a))
      (fun v ↦ translated_sections Φ Ψ j C₀ v f))
    (hcont : ∀ v f, Continuous (fun z : N × N ↦ (Ψ f).val (ι z.2) ((Φ v).val (ι z.1))))
    (hdom : ∀ v f, ∃ d₀ : N → ℝ, Integrable d₀ μ ∧
      ∀ᶠ t in atTop, ∀ᵐ n ∂μ, ‖(Ψ f).val (ι (c t n)) ((Φ v).val (ι n))‖ ≤ d₀ n) :
    (∀ v (ξ : Edual), Integrable (fun n ↦ Λ ξ ((Φ v).val (ι n))) μ) ∧
    harishChandra P I ∧
    ∃ T : IntertwiningMap X₊ (O).obj.ρ,
      (∀ v (ξ : Edual), ξ.val (q₂ (T v)) = ∫ n, Λ ξ ((Φ v).val (ι n)) ∂μ) ∧
      (∀ T' : IntertwiningMap X₊ (O).obj.ρ,
        (∀ v (ξ : Edual), ξ.val (q₂ (T' v)) = ∫ n, Λ ξ ((Φ v).val (ι n)) ∂μ) → T' = T) ∧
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

  have := P.finite
  have := Q.finite
  have : Module.Finite ℂ P.group.Lie := Module.Finite.of_injective P.embedding.toLinearMap P.injective
  obtain ⟨u, s, _, hs, hu, _, _, hc⟩ := A.iwasawa
  obtain ⟨u₁, hu₁⟩ := ho.decomposition
  have hx : ∀ Y Z, A.j Y = P.embedding Z → ∃ U, A.r Y = Q.embedding U ∧
      ν (A.r Y) = 0 ∧ halfTrace A.r Y = 0 ∧
        ∀ f, Q.group.tangent U (e.pull f) = P.group.tangent Z f := by
    intro Y Z h
    obtain ⟨U, rfl, rfl⟩ := A.intersection Y Z h
    exact ⟨U, A.rt _, by rw [A.rt, hν₀], A.halfTrace_compact U, e.tangent U⟩
  have hy : ∀ h Y, ∃ W, A.j W = P.adjoint (e.i h) (A.j Y) ∧
      A.r W = Q.adjoint h (A.r Y) ∧ ν (A.r W) = ν (A.r Y) ∧
      halfTrace A.r W = halfTrace A.r Y := by
    intro h Y
    obtain ⟨W, hw, hr⟩ := A.stable h Y
    exact ⟨W, hw, hr, by rw [hr, hν], A.halfTrace_invariant h Y W hw⟩
  have ha (k) : P.adjoint (e.i k) (B.j (B.t a)) = B.j (B.t a) := by
    rw [B.jt, e.equivariant, ho.fixed]
  have ha' (Z) : ⁅B.t a, B.t Z⁆ = 0 := by
    rw [← B.t.map_lie, ho.central, map_zero]
  obtain ⟨b, hb, _, _, hlong⟩ := standard_sections P e.i B.j A.j B.r A.r B.t A.t ν hτ
    hadm e.pull e.point u s A.rt hs hu hc trace_ad_zero trace_ad_zero trace_ad_zero hx hy
    B.rt (fun Z ↦ (B.jt Z).trans (A.jt Z).symm) u₁ hu₁ (B.t a) ha ha' ho.negative e.closed
    u₀ p₀ hp₀ hu₀ hc₀ θ he hh hθ κ hκ μ ι C₀ c ιE Λ hΛ
  have hi (k f) : (b ((D₋).compact k f)).val = (I).compact.dual k (b f).val :=
    congrArg Subtype.val (b.toIntertwiningMap.isIntertwining _ _ (FreeMonoid.of (.inl k)) f)
  obtain ⟨m, hm', hpair⟩ := dual_sections Φ Ψ j C₀ p₀ hp₀ κ hκ.continuous dk μ w hw hf hm
    Δ hd hK ι hN P.reductive u₀ hdense hc₀ (D₋).compatible.1 (I).compatible.1 F b.toLinearEquiv hi
    (ιE.comp (q₀).toLinearMap) (Λ.comp (q₁).toLinearMap)
    (fun R₁ hR ↦ hb R₁ (fun f v ↦ (hR f v).trans (hΛ _ _))) hA hΦ hΨ _ han
  have htr (v t n) : (Φ v).val (C₀ t * ι n) =
      Complex.exp ((ν a + ρ₀) * t) • (Φ v).val (ι n) := by
    obtain ⟨y, hy, hs⟩ := hχ t
    rw [hy, (Φ v).property, hs]
  rw [B.jt, B.rt] at hlong
  refine hlong (fun v ↦ (Φ v).val) (fun f ↦ (Ψ (b.symm f)).val) m hm' ?_ ?_ ?_
    ha₀ ht₀ hc' hμ htr (fun v f t ↦ (hpair v f t).2) (fun v f t ↦ (hpair v f t).1)
    ?_ ?_ ?_ (fun v f ↦ hdom v (b.symm f))
  · intro v
    simpa only [map_one, Module.End.one_apply] using hΦ v 1
  · intro f
    simpa only [map_one, Module.End.one_apply] using hΨ (b.symm f) 1
  · intro n
    obtain ⟨k, y, hk, hy, _⟩ := hN n
    refine ⟨k, (σ y).comp ιE, hk, fun v ↦ ?_⟩
    rw [hy, (Φ v).property, hΦ]
    rfl
  · intro v f n
    exact ((hcont v (b.symm f)).comp (continuous_const.prodMk continuous_id)).continuousAt
  · intro v f
    simpa only [Function.comp_def, id_eq, map_one] using
      (hcont v (b.symm f)).comp (continuous_id.prodMk (continuous_const (y := (1 : N))))
  · intro v f
    exact Eventually.of_forall fun t ↦ contracted_measurable ι (C₀ t) (c t) (Φ v).val
      (Ψ (b.symm f)).val (hc' t) (ha₀ t) (Complex.exp_ne_zero _) (htr v t) (hpair v f t).1

end Langlands.RealCoveringGroups
