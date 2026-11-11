import LanglandsLean.RepresentationTheory.RealCoveringGroups.PrescribedCompactHighestWeightBounds
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationCartanWeights

/-!
# Actual adjoint comparisons and prescribed highest-weight inequalities

Home node: unitary_shimura.prescribed_highest_weight_level_comparison.
This is the representation-theoretic application of the comparisons.
It is auxiliary to the original theorem: its comparison hypotheses must
still be supplied for the literal componentwise tested coroot set.
Draft: verification is deferred until all remaining sources are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule Module
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance prescribedLevelComparisonRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {E H K V L R J : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K]
  [T2Space K] [ConnectedSpace K]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [LieAlgebra.IsSemisimple ℝ L]

local instance prescribedLevelComparisonTangentFinite :
    FiniteDimensional ℝ (GroupLieAlgebra I K) := by
  change FiniteDimensional ℝ E
  infer_instance

/-- Two-sided actual adjoint comparison and the original four-pi periods
give the prescribed highest-weight criterion and half-integrality. Real
weight values are proved from the periods rather than assumed.

Blueprint: unitary_shimura.prescribed_highest_weight_level_comparison
-/
theorem hasRepresentationLevelAtMost_iff_prescribed_highestWeight_of_adjoint_comparisons
    (f : K →* Rˣ) (hf : ContMDiff I 𝓘(ℝ, R) ∞ f) [Finite f.ker]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (d : GroupLieAlgebra I K →ₗ⁅ℝ⁆ L) (hd : Function.Injective d)
    (hr : LinearMap.range d.toLinearMap = (fixedLieSubalgebra θ).toSubmodule)
    (b : LieSubalgebra ℝ L) [b.IsCartanSubalgebra]
    (hcent : ∀ x : fixedLieSubalgebra θ,
      (∀ y ∈ b ⊓ fixedLieSubalgebra θ, ⁅(x : L), y⁆ = 0) ↔ (x : L) ∈ b)
    (γ : J → ℝ → K) (hs : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ j))
    (h0 : ∀ j, γ j 0 = 1) (hmul : ∀ j s t, γ j (s + t) = γ j s * γ j t)
    (hperiod : ∀ j, γ j (4 * Real.pi) = 1) :
    let A := complexifiedLieSubalgebra (b.comap d)
    let : A.IsCartanSubalgebra :=
      let : (b.comap d).IsCartanSubalgebra :=
        isCartanSubalgebra_comap_of_fixed_range θ hθ d hd hr b hcent
      isCartanSubalgebra_complexifiedLieSubalgebra (b.comap d)
    ∀ {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
      (P : RootPairing A.root ℂ M N) (Δ : P.Base) (H₀ : A),
      (∀ i : A.root, i.1 H₀ = (Δ.height i : ℂ)) →
      ∀ (D : Set A), D.Finite → (∀ X ∈ D, -X ∈ D) →
      (∀ X ∈ D, complexificationPart Complex.reLm
        (X : ℂ ⊗[ℝ] GroupLieAlgebra I K) = 0) →
      (∀ g : compactCartanNormalizer (I := I) A, ∀ X ∈ D,
        cartanNormalizerAdjointHom A (compactCartanNormalizer (I := I) A)
          (compactCartanNormalizer_preserves A) g X ∈ D) →
      (∀ j, ∃ X ∈ D, ∃ g : K,
        (X : ℂ ⊗[ℝ] GroupLieAlgebra I K) =
          complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) g)
            (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := I) (γ j) (h0 j)) ∨
        (X : ℂ ⊗[ℝ] GroupLieAlgebra I K) =
          -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) g)
            (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := I) (γ j) (h0 j))) →
      (∀ X ∈ D, ∃ j, ∃ g : K,
        (X : ℂ ⊗[ℝ] GroupLieAlgebra I K) =
          complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) g)
            (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := I) (γ j) (h0 j)) ∨
        (X : ℂ ⊗[ℝ] GroupLieAlgebra I K) =
          -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) g)
            (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := I) (γ j) (h0 j))) →
      let dρ := complexifiedFiniteRepresentationLieHom hV ρ hρ
      let : LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I K) V := LieRingModule.compLieHom V dρ
      let : LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K) V := LieModule.compLieHom V dρ
      ∀ (highest : Dual ℂ A) (v : V),
        IsHighestWeightVector A (positiveRootSubalgebra A H₀) highest v →
        ∀ k : ℝ, 0 ≤ k →
          (HasRepresentationLevelAtMost hV ρ hρ
            (fun j ↦ rootCompactGenerator (I := I) (γ j) (h0 j)) k ↔
              ∀ X ∈ D, (highest X).re ≤ k) ∧
          ∀ X ∈ D, ∃ n : ℤ, highest X = (n : ℂ) / 2 := by
  classical
  dsimp only
  let : (b.comap d).IsCartanSubalgebra :=
    isCartanSubalgebra_comap_of_fixed_range θ hθ d hd hr b hcent
  let A := complexifiedLieSubalgebra (b.comap d)
  let : A.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra (b.comap d)
  intro M N _ _ _ _ P Δ H₀ hheight D hfinite hneg himag hstable hforward hconverse
  let dρ := complexifiedFiniteRepresentationLieHom hV ρ hρ
  let : LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I K) V := LieRingModule.compLieHom V dρ
  let : LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K) V := LieModule.compLieHom V dρ
  intro highest v hv k hk
  have hhalf := weight_eq_int_div_two_of_adjoint_comparison
    hV ρ hρ A γ hs h0 hmul hperiod D hconverse
  have hreal (X : A) (hX : X ∈ D) (ξ : Dual ℂ A)
      (hξ : weightSpace V (ξ : A → ℂ) ≠ ⊥) : (ξ X).im = 0 := by
    obtain ⟨n, hn⟩ := hhalf X hX ξ hξ
    rw [hn]
    simp
  have hw := weight_norm_le_iff_prescribed_highestWeight_le f hf hV ρ hρ
    θ hθ d hd hr b hcent P Δ H₀ hheight D hfinite hneg himag hstable
      highest v hv hreal k
  have hl := hasRepresentationLevelAtMost_iff_weight_bounds_of_adjoint_comparisons
    hV ρ hρ A (fun j ↦ rootCompactGenerator (I := I) (γ j) (h0 j))
      D hforward hconverse k
  have hhighest : weightSpace V (highest : A → ℂ) ≠ ⊥ := by
    intro hz
    have hmem := hv.2.1
    rw [hz] at hmem
    exact hv.1 hmem
  refine ⟨?_, fun X hX ↦ hhalf X hX highest hhighest⟩
  refine Iff.trans ?_ hw
  simpa only [hk, true_and] using hl

end Langlands.RealCoveringGroups
