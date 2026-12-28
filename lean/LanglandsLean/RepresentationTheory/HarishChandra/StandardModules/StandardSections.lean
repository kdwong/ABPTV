import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.StandardQuotient
import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.SectionCoefficients
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.EvaluationSurjective

/-! # The long operator of an arbitrary standard module from real section estimates

Use algebraic pair modules throughout. The space S receives values of
real group sections. No action of the noncompact group on the finite
vectors is required.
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
  (P : HarishChandraPair K g) {Q : HarishChandraPair H l}
  (i : H →* K) (j : p →ₗ⁅ℂ⁆ g) (j' : q →ₗ⁅ℂ⁆ g)
  (r : p →ₗ⁅ℂ⁆ l) (r' : q →ₗ⁅ℂ⁆ l) (t : l →ₗ⁅ℂ⁆ p) (t' : l →ₗ⁅ℂ⁆ q)
  (ν : LieCharacter ℂ l) {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  (hτ : IsGKModule Q τ d) [(joint τ d).IsIrreducible]

set_option quotPrecheck false
local notation "I" => (Parabolic.induction r' ν τ d P i j')
local notation "O" => (Parabolic.induction r ν τ d P i j)
local notation "X₊" => (joint (I).compact (I).differential)
local notation "M" => (joint τ (action r ν d))
local notation "J" => (inclusion i j)
local notation "F" => (finitePart (I).compact.dual).toSubmodule
local notation "Xdual" => (joint (dual (I).compact) (dualLie (I).compatible))

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3100000
local notation "D₋" => (Parabolic.induction r' (dualCharacter ν) (dual τ) (dualLie hτ) P i j')
local notation "q₀" => (compact_evaluation P i j' r' ν τ d)
local notation "q₁" => (compact_evaluation P i j' r' (dualCharacter ν) (dual τ) (dualLie hτ))

local notation "Edual" => (finitePart τ.dual).toSubmodule

/-- An operator on the actual normalized algebraic inductions, determined by
the scalar integrals against all finite Levi functionals. Nonvanishing is
deduced from compact localization.

Blueprint: unitary_shimura.standard_sections
-/
theorem standard_sections (hadm : Q.group.FiniteMultiplicities τ)
    (φ : P.group.Coord →ₐ[ℂ] Q.group.Coord)
    (hi : ∀ k a, Q.group.point k (φ a) = P.group.point (i k) a)
    (u : g →ₗ[ℂ] q) (s : g →ₗ[ℂ] P.group.Lie) (ht' : ∀ Z, r' (t' Z) = Z)
    (hs : ∀ X, X = j' (u X) + P.embedding (s X)) (hu : ∀ A, u (j' A) = A)
    (hc : ∀ X Z, s (P.embedding Z) = 0 → s (P.embedding ⁅s X,Z⁆) = ⁅s X,Z⁆)
    (hg : ∀ X, LinearMap.trace ℂ g (ad ℂ g X) = 0)
    (hk : ∀ Z, LinearMap.trace ℂ P.group.Lie (ad ℂ P.group.Lie Z) = 0)
    (hl : ∀ Z, LinearMap.trace ℂ l (ad ℂ l Z) = 0)
    (hx : ∀ Y Z, j' Y = P.embedding Z → ∃ A, r' Y = Q.embedding A ∧
      ν (r' Y) = 0 ∧ halfTrace r' Y = 0 ∧ ∀ f, Q.group.tangent A (φ f) = P.group.tangent Z f)
    (hy : ∀ k Y, ∃ W, j' W = P.adjoint (i k) (j' Y) ∧ r' W = Q.adjoint k (r' Y) ∧
      ν (r' W) = ν (r' Y) ∧ halfTrace r' W = halfTrace r' Y)
    (ht : ∀ Z, r (t Z) = Z) (hj : ∀ Z, j (t Z) = j' (t' Z))
    (e₀ : (p × r'.ker) ≃ₗ[ℂ] g) (he₀ : ∀ A (B : r'.ker), e₀ (A,B) = j A + j' B.val)
    (a : p) (ha : ∀ k, P.adjoint (i k) (j a) = j a) (ha' : ∀ Z, ⁅a, t Z⁆ = 0)
    (hneg : LinearMap.ker r.toLinearMap ≤ Submodule.span ℂ
      {Y : p | r Y = 0 ∧ ∃ c : ℝ, c < 0 ∧ ⁅a, Y⁆ = (c : ℂ) • Y})
    (hφ : Function.Surjective φ)
    (u₀ : R → K) (p₀ : C(R, Z₀)) (hp₀ : Topology.IsQuotientMap p₀)
    (hu₀ : ∀ s t, p₀ s = p₀ t ↔ ∃ h, i h * u₀ t = u₀ s)
    (hc₀ : ∀ f, P.group.Regular f → Continuous (f ∘ u₀))
    (θ : K →* K) (he : ∀ k, θ (u₀ k) = u₀ k)
    (hh : ∀ h, ∃ h', θ (i h) = i h')
    (hθ : ∀ f, P.group.Regular f → P.group.Regular (fun k ↦ conj (f (θ k))))
    (κ : N → Z₀) (hκ : Topology.IsOpenEmbedding κ) (μ : Measure N) [Measure.IsOpenPosMeasure μ]
    (ι : N →* G) (A : ℝ → G) (c : ℝ → N → N)
    (ιE : E →ₗ[ℂ] S) (Λ : Edual →ₗ[ℂ] Module.Dual ℂ S)
    (hΛ : ∀ ξ x, Λ ξ (ιE x) = ξ.val x) :
    ∃ b : Representation.Equiv (D₋).obj.ρ Xdual,
      (∀ R₁ : Module.Dual ℂ ((D₋).obj ⊗[ℂ] (I).obj),
        (∀ w v, R₁ (w ⊗ₜ[ℂ] v) = (q₁ w).val (q₀ v)) →
          ∀ z ∈ ((D₋).compact.tprod (I).compact).invariants,
            TensorProduct.lift ((F).subtype.comp b.toLinearMap) z = R₁ z) ∧
      Function.Surjective q₀ ∧ Function.Surjective (fun f : F ↦ q₁ (b.symm f)) ∧
      ∀ (Φ : (I).obj → G → S) (Ψ : F → G → Module.Dual ℂ S)
        (m : (I).obj →ₗ[ℂ] F →ₗ[ℂ] ℝ → ℂ),
      IsAnalyticCoefficient ((I).differential (j a)) (F).subtype.flip m →
      (∀ v, Φ v 1 = ιE (q₀ v)) → (∀ f, Ψ f 1 = Λ (q₁ (b.symm f))) →
      (∀ n, ∃ (k : R) (L : E →ₗ[ℂ] S), p₀ k = κ n ∧
        ∀ v, Φ v (ι n) = L (q₀ ((I).compact (u₀ k) v))) →
      (∀ t n, ι (c t n) * A t = A t * ι n) →
      (∀ n, Tendsto (fun t ↦ c t n) atTop (𝓝 1)) → (∀ t, AEMeasurable (c t) μ) →
      (∀ t, μ.map (c t) = ENNReal.ofReal (Real.exp (2 * (halfTrace r' (t' (r a))).re * t)) • μ) →
      (∀ v t n, Φ v (A t * ι n) =
        Complex.exp ((ν (r a) + (halfTrace r' (t' (r a))).re) * t) • Φ v (ι n)) →
      (∀ v f t, m v f t = ∫ n, Ψ f (ι n) (Φ v (ι n * A t)) ∂μ) →
      (∀ v f t, Measurable (fun n ↦ Ψ f (ι n) (Φ v (ι n * A t)))) →
      (∀ v f n, ContinuousAt (fun w ↦ Ψ f (ι w) (Φ v (ι n))) 1) →
      (∀ v f, Continuous (fun n ↦ Ψ f 1 (Φ v (ι n)))) →
      (∀ v f, ∀ᶠ t in atTop, AEStronglyMeasurable (fun n ↦ Ψ f (ι (c t n)) (Φ v (ι n))) μ) →
      (∀ v f, ∃ d₀ : N → ℝ, Integrable d₀ μ ∧
        ∀ᶠ t in atTop, ∀ᵐ n ∂μ, ‖Ψ f (ι (c t n)) (Φ v (ι n))‖ ≤ d₀ n) →
      (∀ v (ξ : Edual), Integrable (fun n ↦ Λ ξ (Φ v (ι n))) μ) ∧
      harishChandra P I ∧
      ∃ T : IntertwiningMap X₊ (space P J M).toRepresentation,
        (∀ v (ξ : Edual), ξ.val (evaluation P J M (T v)) = ∫ n, Λ ξ (Φ v (ι n)) ∂μ) ∧
        (∀ T' : IntertwiningMap X₊ (space P J M).toRepresentation,
          (∀ v (ξ : Edual), ξ.val (evaluation P J M (T' v)) = ∫ n, Λ ξ (Φ v (ι n)) ∂μ) → T' = T) ∧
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
  obtain ⟨b, hb, hlong⟩ := standard_quotient (N := N) P i j j' r r' t t' ν hτ hadm φ hi
    u s ht' hs hu hc hg hk hl hx hy ht hj e₀ he₀ a ha ha' hneg
  have hsum (U : g) : ∃ Y Z, U = j' Y + P.embedding Z := ⟨_, _, hs U⟩
  have hx₁ : ∀ Y Z, j' Y = P.embedding Z → ∃ A, r' Y = Q.embedding A ∧
      ν (r' Y) + halfTrace r' Y = 0 ∧ ∀ f, Q.group.tangent A (φ f) = P.group.tangent Z f := by
    intro Y Z hZ
    obtain ⟨B,hr,hn,ht,hB⟩ := hx Y Z hZ
    exact ⟨B, hr, by rw [hn, ht, add_zero], hB⟩
  have hy₁ : ∀ k Y, ∃ W, j' W = P.adjoint (i k) (j' Y) ∧ r' W = Q.adjoint k (r' Y) ∧
      ν (r' W) + halfTrace r' W = ν (r' Y) + halfTrace r' Y := by
    intro k Y
    obtain ⟨W, hw, hr, hn, ht⟩ := hy k Y
    exact ⟨W, hw, hr, by rw [hn, ht]⟩
  have hv := compact_values P i j' r' ν τ d hτ φ hi hsum hx₁ hy₁
  have hq := evaluation_surjective P i j' r' ν τ d hτ φ hi hsum hx₁ hy₁ hφ
  have hd : Function.Surjective q₁ := by
    refine evaluation_surjective P i j' r' (dualCharacter ν) (dual τ) (dualLie hτ)
      (contragredient hτ) φ hi hsum ?_ ?_ hφ
    · intro Y Z hYZ
      obtain ⟨B, hr, hn, ht, hB⟩ := hx Y Z hYZ
      refine ⟨B, hr, ?_, hB⟩
      change -ν (r' Y) + halfTrace r' Y = 0
      rw [hn, ht, neg_zero, add_zero]
    · intro k Y
      obtain ⟨W, hw, hr, hn, ht⟩ := hy k Y
      refine ⟨W, hw, hr, ?_⟩
      change -ν (r' W) + halfTrace r' W = -ν (r' Y) + halfTrace r' Y
      rw [hn, ht]
  let e := fun f : F ↦ q₁ (b.symm f)
  have hes : Function.Surjective e := hd.comp b.symm.surjective
  have hsep := compactMultipliers_separate P.group i u₀ p₀ φ hi hφ Q.reductive hp₀
    hu₀ hc₀ θ he hh hθ
  refine ⟨b, hb, hq, hes, ?_⟩
  intro Φ Ψ m hm hΦ hΨ hL ha₀ ht₀ hc' hμ hχ hF hmeas hcont hcon hn hdom
  have h₁ (v : (I).obj) (f : F) : Ψ f 1 (Φ v 1) = (e f).val (q₀ v) := by
    rw [hΦ, hΨ, hΛ]
  have h₀ (f : F) (hf : e f = 0) : Ψ f 1 = 0 := (hΨ f).trans
    ((congrArg Λ hf).trans (map_zero Λ))
  obtain ⟨ho, hz, hne⟩ := OpenCellFormula.of_sections hτ (I).compatible.1 q₀ hq hv
    e hes u₀ p₀ κ hκ hsep ι A (ν (r a)) (halfTrace r' (t' (r a))).re Φ Ψ
    h₁ h₀ hL ha₀ ht₀ hc' hμ hχ hF hmeas hcont hcon hn hdom
  obtain ⟨hfin, T, hT, huni, hker, him, hmul, hhc, hq'⟩ := hlong hm ho hz hne
  refine ⟨?_, hfin, T, ?_, ?_, hker, him, hmul, hhc, hq'⟩
  · intro v ξ
    obtain ⟨f, rfl⟩ := hes ξ
    simpa only [map_one, hΨ, e] using ho.integrable v f
  · intro v ξ
    obtain ⟨f, rfl⟩ := hes ξ
    simpa only [map_one, hΨ, e] using hT v f
  · intro T' h
    apply huni
    intro v f
    simpa only [map_one, hΨ, e] using h v (e f)

end Langlands.RealCoveringGroups
