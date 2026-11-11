import LanglandsLean.RepresentationTheory.RealCoveringGroups.PrescribedHighestWeightLevelComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveCompactRootGeometry

/-!
# Prescribed highest-weight comparison with the original reductive ambient algebra

Home node: unitary_shimura.reductive_prescribed_highest_weight_level.
The original compact group and compact Cartan are unchanged by the derived factorization.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open LieAlgebra LieModule Module
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance reductivePrescribedLevelRegularity :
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
  [HasCentralRadical ℝ L]

local instance reductivePrescribedLevelTangentFinite :
    FiniteDimensional ℝ (GroupLieAlgebra I K) := by
  change FiniteDimensional ℝ E
  infer_instance

/-- The original reductive derived factorization gives the prescribed highest-weight
criterion and half-integrality under the actual two-sided adjoint comparisons.

Blueprint: unitary_shimura.reductive_prescribed_highest_weight_level
-/
theorem hasRepresentationLevelAtMost_iff_prescribed_highestWeight_of_reductive_comparisons
    (f : K →* Rˣ) (hf : ContMDiff I 𝓘(ℝ, R) ∞ f) [Finite f.ker]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (θ : L ≃ₗ⁅ℝ⁆ L) (hZ : ∀ Z ∈ center ℝ L, θ Z = -Z)
    (hθ : IsCartanInvolution (derivedLieEquiv θ))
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
        isCartanSubalgebra_comap_of_reductive_fixed_range θ hZ hθ d hd hr b hcent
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
  let D := derivedSeries ℝ L 1
  let : IsKilling ℝ D := isKilling_derivedSeries
  let bD := b.comap D.incl
  let : bD.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries b
  have hderived (X : GroupLieAlgebra I K) : d X ∈ D :=
    fixedLieSubalgebra_le_derivedSeries_of_neg_on_center θ hZ (by
      change d X ∈ (fixedLieSubalgebra θ).toSubmodule
      rw [← hr]
      exact ⟨X, rfl⟩)
  let d₀ : GroupLieAlgebra I K →ₗ⁅ℝ⁆ D :=
    { toFun := fun X ↦ ⟨d X, hderived X⟩
      map_add' := fun X Y ↦ Subtype.ext (d.map_add X Y)
      map_smul' := fun c X ↦ Subtype.ext (d.map_smul c X)
      map_lie' := fun {X Y} ↦ Subtype.ext (d.map_lie X Y) }
  obtain ⟨dD, _, hdD, hrD, _, huniq, _⟩ := exists_compact_differential_derived θ hZ d hd hr
  have heq : d₀ = dD := huniq d₀ (fun _ ↦ rfl)
  subst dD
  have hc := fixedPart_centralizes_iff_mem_derivedCartan θ hZ b hcent
  dsimp only
  intro M N _ _ _ _ P Δ H₀ hheight C hfinite hneg himag hstable hforward hconverse
  exact hasRepresentationLevelAtMost_iff_prescribed_highestWeight_of_adjoint_comparisons
    f hf hV ρ hρ (derivedLieEquiv θ) hθ d₀ hdD hrD bD hc γ hs h0 hmul hperiod
      P Δ H₀ hheight C hfinite hneg himag hstable hforward hconverse

end Langlands.RealCoveringGroups
