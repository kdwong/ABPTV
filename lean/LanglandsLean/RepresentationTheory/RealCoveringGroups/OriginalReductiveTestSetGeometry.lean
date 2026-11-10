import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalReductiveLevelComparison

/-!
# Geometry of the literal original reductive coroot set

Home node: unitary_shimura.original_reductive_test_set_geometry.
All directions and normalizer actions belong to the original group and Cartan.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open LieAlgebra LieModule Langlands.RootData
open scoped ContDiff Manifold TensorProduct Classical

namespace Langlands.RealCoveringGroups

local instance originalReductiveTestSetRegularity :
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

local instance originalReductiveTestSetTargetFinite : FiniteDimensional ℝ L := by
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

set_option maxHeartbeats 800000 in
include hp hρ hρi hs hi hpf hrange hθ ha hφ he hτ hbStable hcent in
/-- Every literal original tested coroot is an imaginary multiple of a real
vector in the original prescribed fixed Cartan.

Blueprint: unitary_shimura.original_reductive_test_set_geometry
-/
theorem exists_fixed_real_cartan_of_mem_reductiveLevelCorootSet
    (T : ℂ ⊗[ℝ] L)
    (hT : T ∈ reductiveLevelCorootSet (mulAutDifferential θ hs hi) hθ b) :
    ∃ Z : L, Z ∈ b ∧ mulAutDifferential θ hs hi Z = Z ∧ T = Complex.I ⊗ₜ[ℝ] Z := by
  classical
  let θL := mulAutDifferential θ hs hi
  have hC := (original_reductive_levelCorootSet_comparisons
    (EG := EG) (HG := HG) (G := G) (EK := EK) (HK := HK) (K := K) (A := A)
    (IG := IG) (IK := IK)
    p hp ρ hρ hρi θ hs hi hpf hrange hθ a ha φ hφ he hτ b hbStable hcent).2 T hT
  obtain ⟨α, k, hcor⟩ := hC
  let Z₀ := normalizedRootGenerator (φ α)
  have hZ₀ : θL Z₀ = Z₀ := by
    simpa only [Z₀, normalizedRootGenerator, sl2NegativeTranspose_compactGenerator] using
      (hτ α sl2CompactGenerator).symm
  let Z₁ := LieGroups.lieAdjoint (I := IG) (p k) Z₀
  have hZ₁ : θL Z₁ = Z₁ := by
    have h := LieGroups.homLieDifferential_adjoint θ.toMonoidHom hs (p k) Z₀
    change θL Z₁ = LieGroups.lieAdjoint (I := IG) (θ (p k)) (θL Z₀) at h
    rwa [hpf k, hZ₀] at h
  have hmem := reductiveLevelCorootSet_subset_complexifiedCartan θL hθ b hT
  obtain ⟨_, him⟩ := (mem_complexifiedLieSubalgebra_iff b T).mp hmem
  have hIm : Complex.imLm Complex.I = 1 := rfl
  rcases hcor with hcor | hcor
  · have hTZ : T = Complex.I ⊗ₜ[ℝ] Z₁ := by
      simpa only [Z₁, Z₀, complexificationLieEquiv_tmul,
        LieGroups.lieAdjointEquiv_apply] using hcor
    refine ⟨Z₁, ?_, hZ₁, hTZ⟩
    simpa only [hTZ, complexificationPart_tmul, hIm, one_smul] using him
  · have hTZ : T = Complex.I ⊗ₜ[ℝ] (-Z₁) := by
      simpa only [Z₁, Z₀, complexificationLieEquiv_tmul,
        LieGroups.lieAdjointEquiv_apply, TensorProduct.tmul_neg] using hcor
    refine ⟨-Z₁, ?_, by rw [map_neg, hZ₁], hTZ⟩
    simpa only [hTZ, complexificationPart_tmul, hIm, one_smul] using him

end Langlands.RealCoveringGroups

