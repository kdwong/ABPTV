import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalConnectedTestSetInvariance
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveCompactNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductivePrescribedHighestWeightLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanPullback

/-!
# Highest-weight level on the original connected compact source

Home node: unitary_shimura.original_reductive_highest_weight.
All comparisons and test-set properties are derived for the original objects.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open LieAlgebra LieModule Module Langlands.RootData
open scoped ContDiff Manifold TensorProduct Classical

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance originalReductiveHighestWeightRegularity :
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

local instance originalReductiveHighestWeightTargetFinite : FiniteDimensional ℝ L := by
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

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

set_option maxHeartbeats 1500000 in
include hρ hρi hpf hθ hφ he hτ hbStable in
/-- The original reductive coroot set gives the prescribed highest-weight
criterion and half-integrality on the original connected compact source.

Blueprint: unitary_shimura.original_reductive_highest_weight
-/
theorem hasRepresentationLevelAtMost_iff_original_reductive_highestWeight
    [Finite p.ker]
    (γ : a.root → ℝ → K) (hγ : ∀ α, ContMDiff 𝓘(ℝ, ℝ) IK ∞ (γ α))
    (h0 : ∀ α, γ α 0 = 1) (hmul : ∀ α s t, γ α (s + t) = γ α s * γ α t)
    (hperiod : ∀ α, γ α (4 * Real.pi) = 1)
    (hproject : ∀ α, LieGroups.homLieDifferential (I := IK) (J := IG) p
      (rootCompactGenerator (I := IK) (γ α) (h0 α)) = normalizedRootGenerator (φ α))
    (hV : Module.Finite ℂ V) (σ : Representation ℂ K V) [Representation.IsIrreducible σ]
    (hσ : IsSmoothFiniteRepresentation (I := IK) hV σ) :
    let θL := mulAutDifferential θ hs hi
    let hZ := neg_on_center_of_neg_on_cartan θL a ha
    let d := LieGroups.homLieHom p hp
    let hd := injective_mfderiv_of_finite_ker p hp
    let B := complexifiedLieSubalgebra (b.comap d)
    let : B.IsCartanSubalgebra :=
      let : (b.comap d).IsCartanSubalgebra :=
        isCartanSubalgebra_comap_of_reductive_fixed_range θL hZ hθ d hd hrange b hcent
      isCartanSubalgebra_complexifiedLieSubalgebra (b.comap d)
    let c := d.toLinearMap.baseChange ℂ
    let D : Set B := {X | c (X : ℂ ⊗[ℝ] GroupLieAlgebra IK K) ∈
      reductiveLevelCorootSet θL hθ b}
    ∀ {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
      (P : RootPairing B.root ℂ M N) (Δ : P.Base) (H₀ : B),
      (∀ α : B.root, α.1 H₀ = (Δ.height α : ℂ)) →
      let dσ := complexifiedFiniteRepresentationLieHom hV σ hσ
      let : LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra IK K) V := LieRingModule.compLieHom V dσ
      let : LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra IK K) V := LieModule.compLieHom V dσ
      ∀ (highest : Dual ℂ B) (v : V),
        IsHighestWeightVector B (positiveRootSubalgebra B H₀) highest v →
        ∀ k : ℝ, 0 ≤ k →
          (HasRepresentationLevelAtMost hV σ hσ
            (fun α ↦ rootCompactGenerator (I := IK) (γ α) (h0 α)) k ↔
              ∀ X ∈ D, (highest X).re ≤ k) ∧
          ∀ X ∈ D, ∃ n : ℤ, highest X = (n : ℂ) / 2 := by
  classical
  dsimp only
  let θL := mulAutDifferential θ hs hi
  have hZ := neg_on_center_of_neg_on_cartan θL a ha
  let d := LieGroups.homLieHom p hp
  have hd : Function.Injective d := injective_mfderiv_of_finite_ker p hp
  let B := complexifiedLieSubalgebra (b.comap d)
  let : (b.comap d).IsCartanSubalgebra :=
    isCartanSubalgebra_comap_of_reductive_fixed_range θL hZ hθ d hd hrange b hcent
  let : B.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra (b.comap d)
  let c := d.toLinearMap.baseChange ℂ
  let CSet := reductiveLevelCorootSet θL hθ b
  let D : Set B := {X | c (X : ℂ ⊗[ℝ] GroupLieAlgebra IK K) ∈ CSet}
  let Z (α : a.root) := rootCompactGenerator (I := IK) (γ α) (h0 α)
  have hcmp := original_reductive_levelCorootSet_comparisons
    (EG := EG) (HG := HG) (G := G) (EK := EK) (HK := HK) (K := K) (A := A)
    (IG := IG) (IK := IK)
    p hp ρ hρ hρi θ hs hi hpf hrange hθ a ha φ hφ he hτ b hbStable hcent
  have hsubset : CSet ⊆ complexifiedLieSubalgebra b :=
    reductiveLevelCorootSet_subset_complexifiedCartan θL hθ b
  obtain ⟨hci, _, _, hforward, hconverse⟩ :=
    adjoint_comparisons_on_complexified_comap p hp b Z CSet hsubset
      (by
        intro α
        obtain ⟨T, hT, k, hcor⟩ := hcmp.1 α
        exact ⟨T, hT, k, by simpa only [Z, hproject] using hcor⟩)
      (by
        intro T hT
        obtain ⟨α, k, hcor⟩ := hcmp.2 T hT
        exact ⟨α, k, by simpa only [Z, hproject] using hcor⟩)
  have hfinite : D.Finite := Set.Finite.preimage
    ((hci.comp Subtype.val_injective).injOn) (finite_reductiveLevelCorootSet θL hθ b)
  have hneg (X : B) (hX : X ∈ D) : -X ∈ D := by
    change c (-((X : B) : ℂ ⊗[ℝ] GroupLieAlgebra IK K)) ∈ CSet
    rw [map_neg]
    exact neg_mem_reductiveLevelCorootSet θL hθ b hbStable _ hX
  have himag (X : B) (hX : X ∈ D) :
      complexificationPart Complex.reLm (X : ℂ ⊗[ℝ] GroupLieAlgebra IK K) = 0 := by
    obtain ⟨Y, _, _, hY⟩ := exists_fixed_real_cartan_of_mem_reductiveLevelCorootSet
      p hp ρ hρ hρi θ hs hi hpf hrange hθ a ha φ hφ he hτ b hbStable hcent _ hX
    apply hd
    have h := congrArg (complexificationPart Complex.reLm) hY
    simpa only [c, complexificationPart_baseChange, complexificationPart_tmul,
      show Complex.reLm Complex.I = (0 : ℝ) from rfl, zero_smul,
      LieHom.coe_toLinearMap, map_zero] using h
  have hnat (k : K) (T : ℂ ⊗[ℝ] GroupLieAlgebra IK K) :
      c (complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IK) k) T) =
        complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (p k)) (c T) := by
    induction T using TensorProduct.induction_on with
    | zero => simp
    | tmul s X =>
      simp only [c, complexificationLieEquiv_tmul, LinearMap.baseChange_tmul]
      congr 1
      exact LieGroups.homLieDifferential_adjoint p hp k X
    | add T U hT hU => simp only [map_add, hT, hU]
  have hstable (g : compactCartanNormalizer (I := IK) B) (X : B) (hX : X ∈ D) :
      cartanNormalizerAdjointHom B (compactCartanNormalizer (I := IK) B)
        (compactCartanNormalizer_preserves B) g X ∈ D := by
    have hb := reductive_ambientCartan_preserved_of_compactCartan_normalizes
      p hp θL hZ hθ hrange b hcent (g : K) g.property
    change c (complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IK) (g : K))
      (X : ℂ ⊗[ℝ] GroupLieAlgebra IK K)) ∈ CSet
    rw [hnat]
    exact lieAdjoint_mem_reductiveLevelCorootSet_of_normalizes
      (EG := EG) (HG := HG) (G := G) (EK := EK) (HK := HK) (K := K) (A := A)
      (IG := IG) (IK := IK)
      p hp ρ hρ hρi θ hs hi hpf hθ b (g : K) hb _ hX
  let f := ρ.comp p
  have hf : ContMDiff IK 𝓘(ℝ, A) ∞ f := hρ.comp hp
  let : Finite f.ker := by
    rw [show f = ρ.comp p from rfl, MonoidHom.ker_comp_of_injective p ρ hρi]
    infer_instance
  intro M N _ _ _ _ P Δ H₀ hheight
  let dσ := complexifiedFiniteRepresentationLieHom hV σ hσ
  let : LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra IK K) V := LieRingModule.compLieHom V dσ
  let : LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra IK K) V := LieModule.compLieHom V dσ
  intro highest v hv k hk
  exact hasRepresentationLevelAtMost_iff_prescribed_highestWeight_of_reductive_comparisons
    f hf hV σ hσ θL hZ hθ d hd hrange b hcent γ hγ h0 hmul hperiod
      P Δ H₀ hheight D hfinite hneg himag hstable hforward hconverse highest v hv k hk

end Langlands.RealCoveringGroups

