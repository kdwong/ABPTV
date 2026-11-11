import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalDerivedComponentComparison

/-!
# The complete original reductive level-coroot comparison

Home node: unitary_shimura.original_reductive_level_comparison.
Both directions use the literal original coroot union and unchanged normalized family.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open LieAlgebra LieModule Langlands.RootData
open scoped ContDiff Manifold TensorProduct Classical

namespace Langlands.RealCoveringGroups

local instance originalReductiveComparisonRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {EG HG G EK HK K A : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [T2Space G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [IK.Boundaryless]
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]
  [T2Space K] [CompactSpace K] [ConnectedSpace K]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]

local notation "L" => GroupLieAlgebra IG G

local instance originalReductiveComparisonTargetFinite : FiniteDimensional ℝ L := by
  change FiniteDimensional ℝ EG
  infer_instance

variable [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
  (p : K →* G) (hp : ContMDiff IK IG ∞ p)
  (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
  (θ : MulAut G) (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG IG ∞ θ.symm)
  (hpf : ∀ k, θ (p k) = p k)
  (hrange : LinearMap.range (LieGroups.homLieHom p hp).toLinearMap =
    (fixedLieSubalgebra (mulAutDifferential θ hs hi)).toSubmodule)
  (hθ : IsCartanInvolution (derivedLieEquiv (mulAutDifferential θ hs hi)))
  (a : LieSubalgebra ℝ (GroupLieAlgebra IG G)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]
  (ha : ∀ H : a, mulAutDifferential θ hs hi (H : (GroupLieAlgebra IG G)) = -(H : (GroupLieAlgebra IG G)))
  (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ (GroupLieAlgebra IG G))
  (hφ : ∀ α, φ α ≠ 0)
  (he : ∀ α, φ α sl2E ∈ weightSpace (GroupLieAlgebra IG G) (α.1 : a → ℝ))
  (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = mulAutDifferential θ hs hi (φ α X))
  (b : LieSubalgebra ℝ (GroupLieAlgebra IG G)) [b.IsCartanSubalgebra]
  (hbStable : ∀ X ∈ b, mulAutDifferential θ hs hi X ∈ b)
  (hcent : ∀ X : fixedLieSubalgebra (mulAutDifferential θ hs hi),
    (∀ Y ∈ b ⊓ fixedLieSubalgebra (mulAutDifferential θ hs hi), ⁅(X : (GroupLieAlgebra IG G)), Y⁆ = 0) ↔
      (X : (GroupLieAlgebra IG G)) ∈ b)

set_option maxHeartbeats 1500000 in
include hp hρ hρi hs hi hpf hrange hθ ha hφ he hτ hbStable hcent in
/-- Every original normalized split generator and every member of the literal
original reductive coroot union compare in both directions under the unchanged
original connected compact group, up to sign.

Blueprint: unitary_shimura.original_reductive_level_comparison
-/
theorem original_reductive_levelCorootSet_comparisons :
    (∀ α : a.root,
      ∃ T ∈ reductiveLevelCorootSet (mulAutDifferential θ hs hi) hθ b, ∃ k : K,
        T = complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (p k))
            (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α)) ∨
          T = -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (p k))
            (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α))) ∧
    ∀ T ∈ reductiveLevelCorootSet (mulAutDifferential θ hs hi) hθ b,
      ∃ (α : a.root) (k : K),
        T = complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (p k))
            (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α)) ∨
          T = -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (p k))
            (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α)) := by
  classical
  let θL := mulAutDifferential θ hs hi
  let D := derivedSeries ℝ L 1
  let : IsKilling ℝ D := isKilling_derivedSeries
  let : LieAlgebra.IsSemisimple ℝ D := inferInstance
  let aD := a.comap D.incl
  let : aD.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries a
  let : IsTriangularizable ℝ aD D := isTriangularizable_comap_ideal a D
  obtain ⟨q, hq⟩ := exists_rootEquiv_derivedCartan_of_hasCentralRadical a
  have hcomponents := original_derived_component_levelCorootSet_comparisons
    (EG := EG) (HG := HG) (G := G) (EK := EK) (HK := HK) (K := K) (A := A)
    (IG := IG) (IK := IK)
    p hp ρ hρ hρi θ hs hi hpf hrange hθ a ha φ hφ he hτ b hbStable hcent q hq
  constructor
  · intro α
    obtain ⟨I, ⟨hI, hspace⟩, _⟩ := exists_unique_atomic_ideal_rootSpace_le aD (q α)
    let : IsKilling ℝ I := isKilling_ideal I
    let bD := b.comap D.incl
    let : bD.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries b
    let bI := bD.comap I.incl
    let : bI.IsCartanSubalgebra := isCartanSubalgebra_comap_of_complementary_ideal bD I Iᶜ
      (LieSubmodule.isCompl_toSubmodule.mpr (isCompl_compl (x := I)))
    let bIC := complexifiedLieSubalgebra bI
    let : bIC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra bI
    let : IsKilling ℂ (ℂ ⊗[ℝ] I) := isKilling_complexification
    let Δ := Classical.choice (RootPairing.nonempty_base (IsKilling.rootSystem bIC))
    obtain ⟨T, hT, k, hcor⟩ := (hcomponents ⟨I, hI⟩ Δ).1 (q α) hspace
    exact ⟨T, hT, k, by simpa only [q.symm_apply_apply] using hcor⟩
  · intro T hT
    obtain ⟨I, Δ, U, hU, hUT⟩ := exists_component_levelCorootSet_of_mem θL hθ b T hT
    obtain ⟨α, k, hcor⟩ := (hcomponents I Δ).2 U hU
    exact ⟨α, k, by simpa only [hUT] using hcor⟩

end Langlands.RealCoveringGroups

