import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalComponentInclusionComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalComponentRootFamily
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveLevelCorootSet
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveCartanRootSystem

/-!
# Original derived component contributions to the level comparison

Home node: unitary_shimura.original_reductive_level_comparison.
Every homomorphism is restricted from the unchanged original normalized family.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open LieAlgebra LieModule Langlands.RootData
open scoped ContDiff Manifold TensorProduct Classical

namespace Langlands.RealCoveringGroups

local instance originalDerivedComponentRegularity :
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

local instance originalDerivedComponentTargetFinite : FiniteDimensional ℝ L := by
  change FiniteDimensional ℝ EG
  infer_instance

private theorem nonempty_split_roots_of_simple
    {U : Type*} [LieRing U] [LieAlgebra ℝ U] [FiniteDimensional ℝ U]
    [IsKilling ℝ U] [LieAlgebra.IsSimple ℝ U]
    (a : LieSubalgebra ℝ U) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a U] :
    Nonempty a.root := by
  classical
  let P := IsKilling.rootSystem a
  let : Nontrivial (Module.Dual ℝ a) := RootPairing.IsIrreducible.nontrivial P
  by_contra hn
  let : IsEmpty a.root := not_nonempty_iff.mp hn
  have hz : Submodule.span ℝ (Set.range P.root) = ⊥ := by
    rw [Set.range_eq_empty P.root, Submodule.span_empty]
  have ht := RootPairing.IsRootSystem.span_root_eq_top (P := P)
  exact (bot_ne_top : (⊥ : Submodule ℝ (Module.Dual ℝ a)) ≠ ⊤) (hz.symm.trans ht)

private theorem transport_component_comparisons
    {A₀ A₁ B₀ U₀ V₀ W₀ J₀ : Type*} [AddCommGroup V₀]
    (S₀ : Set U₀) (D₀ : Set V₀) (P₀ : A₀ → Prop)
    (e₀ : A₀ → A₁) (r₀ : B₀ → A₀) (z₀ : A₁ → W₀) (g₀ : B₀ → W₀)
    (F₀ : J₀ → W₀ → V₀) (c₀ t₀ : U₀ → V₀)
    (hmap : ∀ u, c₀ u = t₀ u)
    (hgen : ∀ b, g₀ b = z₀ (e₀ (r₀ b)))
    (hcoverage : ∀ a, P₀ a → ∃ b, r₀ b = a)
    (hmember : ∀ u ∈ S₀, t₀ u ∈ D₀)
    (hforward : ∀ b, ∃ u ∈ S₀, ∃ k,
      c₀ u = F₀ k (g₀ b) ∨ c₀ u = -F₀ k (g₀ b))
    (hconverse : ∀ u ∈ S₀, ∃ b k,
      c₀ u = F₀ k (g₀ b) ∨ c₀ u = -F₀ k (g₀ b)) :
    (∀ a, P₀ a → ∃ T ∈ D₀, ∃ k,
      T = F₀ k (z₀ (e₀ a)) ∨ T = -F₀ k (z₀ (e₀ a))) ∧
    ∀ u ∈ S₀, ∃ a k, t₀ u = F₀ k (z₀ a) ∨ t₀ u = -F₀ k (z₀ a) := by
  constructor
  · intro a ha
    obtain ⟨b, hb⟩ := hcoverage a ha
    obtain ⟨u, hu, k, hcor⟩ := hforward b
    have hnorm := (hgen b).trans (congrArg (fun a ↦ z₀ (e₀ a)) hb)
    have hA := congrArg (F₀ k) hnorm
    refine ⟨t₀ u, hmember u hu, k, ?_⟩
    rcases hcor with hcor | hcor
    · exact Or.inl ((hmap u).symm.trans (hcor.trans hA))
    · exact Or.inr ((hmap u).symm.trans
        (hcor.trans (congrArg (fun v : V₀ ↦ -v) hA)))
  · intro u hu
    obtain ⟨b, k, hcor⟩ := hconverse u hu
    have hA := congrArg (F₀ k) (hgen b)
    refine ⟨e₀ (r₀ b), k, ?_⟩
    rcases hcor with hcor | hcor
    · exact Or.inl ((hmap u).symm.trans (hcor.trans hA))
    · exact Or.inr ((hmap u).symm.trans
        (hcor.trans (congrArg (fun v : V₀ ↦ -v) hA)))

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

set_option maxHeartbeats 3000000 in
include hp hρ hρi hs hi hpf hrange hθ ha hφ he hτ hbStable hcent in
/-- Each original atomic derived ideal contributes the comparison for all roots
it supports, and returns every one of its literal tested coroots to the unchanged
original split family.

Blueprint: unitary_shimura.original_reductive_level_comparison
-/
theorem original_derived_component_levelCorootSet_comparisons :
    let D := derivedSeries ℝ L 1
    let : IsKilling ℝ D := isKilling_derivedSeries
    let : LieAlgebra.IsSemisimple ℝ D := inferInstance
    let aD := a.comap D.incl
    let : aD.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries a
    let : IsTriangularizable ℝ aD D := isTriangularizable_comap_ideal a D
    ∀ q : a.root ≃ aD.root,
      (∀ (α : a.root) (H : aD), (q α).1 H = α.1 ⟨H.1, H.2⟩) →
      ∀ I : {I : LieIdeal ℝ D // IsAtom I},
        let : IsKilling ℝ I.1 := isKilling_ideal I.1
        let θD := derivedLieEquiv (mulAutDifferential θ hs hi)
        let θI := (exists_cartanInvolution_ideal θD hθ I.1).choose
        let bD := b.comap D.incl
        let : bD.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries b
        let bI := bD.comap I.1.incl
        let : bI.IsCartanSubalgebra := isCartanSubalgebra_comap_of_complementary_ideal bD I.1 I.1ᶜ
          (LieSubmodule.isCompl_toSubmodule.mpr (isCompl_compl (x := I.1)))
        let bIC := complexifiedLieSubalgebra bI
        let : bIC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra bI
        let : IsKilling ℂ (ℂ ⊗[ℝ] I.1) := isKilling_complexification
        ∀ Δ : (IsKilling.rootSystem bIC).Base,
          (∀ δ : aD.root,
            (rootSpace aD (δ.1 : aD → ℝ)).toSubmodule ≤ I.1.toSubmodule →
            ∃ T ∈ reductiveLevelCorootSet (mulAutDifferential θ hs hi) hθ b, ∃ k : K,
              T = complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (p k))
                  (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ (q.symm δ))) ∨
                T = -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (p k))
                  (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ (q.symm δ)))) ∧
          ∀ U ∈ levelCorootSet bIC (complexificationLieEquiv θI) Δ,
            ∃ (α : a.root) (k : K),
              D.incl.toLinearMap.baseChange ℂ (I.1.incl.toLinearMap.baseChange ℂ U) =
                complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (p k))
                  (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α)) ∨
              D.incl.toLinearMap.baseChange ℂ (I.1.incl.toLinearMap.baseChange ℂ U) =
                -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (p k))
                  (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α)) := by
  classical
  intro D _ _ aD _ _ q hq I _ θD θI bD _ bI _ bIC _ _ Δ
  let : LieAlgebra.IsSimple ℝ I.1 := LieAlgebra.IsSemisimple.isSimple_of_isAtom I.1 I.2
  let θL := mulAutDifferential θ hs hi
  have hθI := (exists_cartanInvolution_ideal θD hθ I.1).choose_spec.1
  have hCartanI := (exists_cartanInvolution_ideal θD hθ I.1).choose_spec.2
  have hcomp : IsCompl I.1.toSubmodule I.1ᶜ.toSubmodule :=
    LieSubmodule.isCompl_toSubmodule.mpr (isCompl_compl (x := I.1))
  let aI := aD.comap I.1.incl
  let : aI.IsCartanSubalgebra := isCartanSubalgebra_comap_of_complementary_ideal aD I.1 I.1ᶜ hcomp
  let : IsTriangularizable ℝ aI I.1 := isTriangularizable_comap_ideal aD I.1
  let : Nonempty aI.root := nonempty_split_roots_of_simple aI
  have haD (H : aD) : θD (H : D) = -(H : D) :=
    Subtype.ext (ha ⟨H.1, H.2⟩)
  have haI (H : aI) : θI (H : I.1) = -(H : I.1) := by
    apply Subtype.ext
    rw [hθI, haD ⟨H.1, H.2⟩]
    rfl
  let φD (δ : aD.root) := sl2HomDerived (φ (q.symm δ))
  have hφD (δ : aD.root) : φD δ ≠ 0 :=
    (sl2HomDerived_ne_zero_iff _).mpr (hφ (q.symm δ))
  have heD (δ : aD.root) : φD δ sl2E ∈ weightSpace D (δ.1 : aD → ℝ) := by
    as_aux_lemma =>
      apply (mem_weightSpace _ _).mpr
      intro H
      apply Subtype.ext
      change ⁅(H.1 : L), φ (q.symm δ) sl2E⁆ = δ.1 H • φ (q.symm δ) sl2E
      have hv := (mem_weightSpace _ _).mp (he (q.symm δ)) (⟨H.1, H.2⟩ : a)
      change ⁅(H.1 : L), φ (q.symm δ) sl2E⁆ =
        (q.symm δ).1 (⟨H.1, H.2⟩ : a) • φ (q.symm δ) sl2E at hv
      rw [← hq (q.symm δ) H, q.apply_symm_apply] at hv
      exact hv
  have hτD (δ : aD.root) (X : SpecialLinear.sl (Fin 2) ℝ) :
      φD δ (sl2NegativeTranspose X) = θD (φD δ X) := by
    apply Subtype.ext
    exact hτ (q.symm δ) X
  obtain ⟨r, φI, hφIncl, hφI, heI, hτI, hZI, hcoverage⟩ :=
    exists_original_component_root_family aD θD hθ φD hφD heD hτD I.1 I.2 θI hθI
  have hZ : ∀ Z ∈ center ℝ L, θL Z = -Z := neg_on_center_of_neg_on_cartan θL a ha
  have hbStableI (X : I.1) (hX : X ∈ bI) : θI X ∈ bI := by
    change ((θI X : D) : L) ∈ b
    rw [hθI]
    exact hbStable X hX
  have hcentD := fixedPart_centralizes_iff_mem_derivedCartan θL hZ b hcent
  have hcentI (X : fixedLieSubalgebra θI) :
      (∀ Y ∈ bI ⊓ fixedLieSubalgebra θI, ⁅(X : I.1), Y⁆ = 0) ↔ (X : I.1) ∈ bI := by
    as_aux_lemma =>
      have hX : θD (X : D) = (X : D) := by
        rw [← hθI, (mem_fixedLieSubalgebra θI (X : I.1)).mp X.property]
      have hc := fixedPart_centralizes_iff_mem_complementary_ideal bD θD hθ
        I.1 I.1ᶜ hcomp hcentD (X : I.1) hX
      constructor
      · intro h
        apply hc.mp
        intro Y hY hYfix
        have hYI : θI Y = Y := Subtype.ext ((hθI Y).trans hYfix)
        exact h Y ⟨hY, (mem_fixedLieSubalgebra θI Y).mpr hYI⟩
      · intro h Y hY
        exact hc.mpr h Y hY.1 (by
          rw [← hθI, (mem_fixedLieSubalgebra θI Y).mp hY.2])
  have hθIambient (X : I.1) : ((θI X : D) : L) = θL ((X : D) : L) :=
    congrArg Subtype.val (hθI X)
  have hcomponent := original_component_inclusion_levelCorootSet_comparisons
    (EG := EG) (HG := HG) (G := G) (EK := EK) (HK := HK) (K := K) (A := A)
    (IG := IG) (IK := IK)
    p hp ρ hρ hρi θ hs hi hpf hrange hZ hθ I.1 θI hCartanI hθIambient
      aI haI φI hφI heI hτI bI hbStableI hcentI
  obtain ⟨hforward, hconverse⟩ := hcomponent Δ
  let j := D.incl.comp I.1.incl
  have hjval (X : I.1) : j X = ((X : D) : L) := rfl
  have hφDval (δ : aD.root) (X : SpecialLinear.sl (Fin 2) ℝ) :
      (φD δ X : L) = φ (q.symm δ) X := by
    have h := congrArg (fun f : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L ↦ f X)
      (sl2HomDerived_incl (φ (q.symm δ)))
    change (φD δ X : L) = φ (q.symm δ) X at h
    exact h
  have hgen (β : aI.root) : j (normalizedRootGenerator (φI β)) =
      normalizedRootGenerator (φ (q.symm (r β))) := by
    as_aux_lemma =>
      change j (φI β sl2CompactGenerator) = φ (q.symm (r β)) sl2CompactGenerator
      rw [hjval]
      exact (congrArg Subtype.val (hφIncl β sl2CompactGenerator)).trans
        (hφDval (r β) sl2CompactGenerator)
  have hinc (U : ℂ ⊗[ℝ] I.1) :
      j.toLinearMap.baseChange ℂ U =
        D.incl.toLinearMap.baseChange ℂ (I.1.incl.toLinearMap.baseChange ℂ U) := by
    as_aux_lemma =>
      induction U using TensorProduct.induction_on with
      | zero => simp
      | tmul c X =>
          simp only [LinearMap.baseChange_tmul]
          change c ⊗ₜ[ℝ] j X = c ⊗ₜ[ℝ] ((X : D) : L)
          exact congrArg (fun Y : L ↦ c ⊗ₜ[ℝ] Y) (hjval X)
      | add U V hU hV => simp only [map_add, hU, hV]
  have hF : ∀ β : aI.root,
      ∃ U ∈ levelCorootSet bIC (complexificationLieEquiv θI) Δ, ∃ k : K,
        j.toLinearMap.baseChange ℂ U =
          complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (p k))
            (Complex.I ⊗ₜ[ℝ] j (normalizedRootGenerator (φI β))) ∨
        j.toLinearMap.baseChange ℂ U =
          -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (p k))
            (Complex.I ⊗ₜ[ℝ] j (normalizedRootGenerator (φI β))) := hforward
  have hC : ∀ U ∈ levelCorootSet bIC (complexificationLieEquiv θI) Δ,
      ∃ (β : aI.root) (k : K),
        j.toLinearMap.baseChange ℂ U =
          complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (p k))
            (Complex.I ⊗ₜ[ℝ] j (normalizedRootGenerator (φI β))) ∨
        j.toLinearMap.baseChange ℂ U =
          -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (p k))
            (Complex.I ⊗ₜ[ℝ] j (normalizedRootGenerator (φI β))) := hconverse
  have hmember (U : ℂ ⊗[ℝ] I.1)
      (hU : U ∈ levelCorootSet bIC (complexificationLieEquiv θI) Δ) :
      D.incl.toLinearMap.baseChange ℂ (I.1.incl.toLinearMap.baseChange ℂ U) ∈
        reductiveLevelCorootSet (mulAutDifferential θ hs hi) hθ b :=
    mem_reductiveLevelCorootSet_of_component_mem (mulAutDifferential θ hs hi)
      hθ b I.1 I.2 θI hθI Δ U hU
  exact transport_component_comparisons
    (A₀ := aD.root) (A₁ := a.root) (B₀ := aI.root)
    (U₀ := ℂ ⊗[ℝ] I.1) (V₀ := ℂ ⊗[ℝ] L) (W₀ := L) (J₀ := K)
    (levelCorootSet bIC (complexificationLieEquiv θI) Δ)
    (reductiveLevelCorootSet (mulAutDifferential θ hs hi) hθ b)
    (fun δ ↦ (rootSpace aD (δ.1 : aD → ℝ)).toSubmodule ≤ I.1.toSubmodule)
    q.symm r (fun α ↦ normalizedRootGenerator (φ α))
    (fun β ↦ j (normalizedRootGenerator (φI β)))
    (fun k Z ↦ complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (p k))
      (Complex.I ⊗ₜ[ℝ] Z))
    (j.toLinearMap.baseChange ℂ)
    (fun U ↦ D.incl.toLinearMap.baseChange ℂ (I.1.incl.toLinearMap.baseChange ℂ U))
    hinc hgen (fun δ hδ ↦ (hcoverage δ).mp hδ) hmember hF hC

end Langlands.RealCoveringGroups

