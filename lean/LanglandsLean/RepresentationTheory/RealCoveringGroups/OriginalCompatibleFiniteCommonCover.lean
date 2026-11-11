import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompatiblePositiveCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanFiniteCommonCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAmbientCoveringMaps
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonCoverOriginalCompactSubgroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonCartanNormalization

/-!
# One finite common cover with the original three inverse images

The same corrected original Lie equivalence determines the actual finite
graph cover, its ambient projections, and the original compact, Borel
and Cartan comparisons. All correcting elements and the exact actual
adjoint formula are retained for the eventual parameter identification.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology LieAlgebra LieModule
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator NNReal

namespace Langlands.RealCoveringGroups

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

local instance originalCompatibleFiniteCommonRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance originalCompatibleFiniteCommonFiniteDimensional
    {EE E : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE]
    [FiniteDimensional ℝ EE] [Group E] [TopologicalSpace E] [ChartedSpace EE E] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, EE) E) :=
  inferInstanceAs (FiniteDimensional ℝ EE)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 9000000 in
/-- The same actual original inner correction gives a finite connected
common covering with equal full original compact, Borel and Cartan
inverse images. The original faithful Cartan realizations and original
normalized target root family derive all compatibility corrections.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_compatible_finite_common_cover
    {EG₁ EG₂ EK₁ EK₂ G₁ G₂ : Type*}
    [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁] [FiniteDimensional ℝ EG₁]
    [NormedAddCommGroup EG₂] [NormedSpace ℝ EG₂] [FiniteDimensional ℝ EG₂]
    [NormedAddCommGroup EK₁] [NormedSpace ℝ EK₁] [FiniteDimensional ℝ EK₁]
    [NormedAddCommGroup EK₂] [NormedSpace ℝ EK₂] [FiniteDimensional ℝ EK₂]
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [T2Space G₁]
    [ChartedSpace EG₁ G₁] [LieGroup 𝓘(ℝ, EG₁) ∞ G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [T2Space G₂]
    [ChartedSpace EG₂ G₂] [LieGroup 𝓘(ℝ, EG₂) ∞ G₂]
    (θ₁ : MulAut G₁) (θ₂ : MulAut G₂)
    (hs₁ : ContMDiff 𝓘(ℝ, EG₁) 𝓘(ℝ, EG₁) ∞ θ₁)
    (hi₁ : ContMDiff 𝓘(ℝ, EG₁) 𝓘(ℝ, EG₁) ∞ θ₁.symm)
    (hs₂ : ContMDiff 𝓘(ℝ, EG₂) 𝓘(ℝ, EG₂) ∞ θ₂)
    (hi₂ : ContMDiff 𝓘(ℝ, EG₂) 𝓘(ℝ, EG₂) ∞ θ₂.symm)
    (hinv₁ : Function.Involutive θ₁) (hinv₂ : Function.Involutive θ₂)
    [CompactSpace (cartanFixedSubgroup θ₁)] [CompactSpace (cartanFixedSubgroup θ₂)]
    [ChartedSpace EK₁ (cartanFixedSubgroup θ₁)]
    [LieGroup 𝓘(ℝ, EK₁) ∞ (cartanFixedSubgroup θ₁)]
    [ChartedSpace EK₂ (cartanFixedSubgroup θ₂)]
    [LieGroup 𝓘(ℝ, EK₂) ∞ (cartanFixedSubgroup θ₂)]
    (hK₁ : ContMDiff 𝓘(ℝ, EK₁) 𝓘(ℝ, EG₁) ∞ (cartanFixedSubgroup θ₁).subtype)
    (hK₂ : ContMDiff 𝓘(ℝ, EK₂) 𝓘(ℝ, EG₂) ∞ (cartanFixedSubgroup θ₂).subtype)
    {n₁ n₂ : ℕ}
    (R₁ : G₁ →* (Matrix (Fin n₁) (Fin n₁) ℝ)ˣ)
    (R₂ : G₂ →* (Matrix (Fin n₂) (Fin n₂) ℝ)ˣ)
    (hR₁ : ContMDiff 𝓘(ℝ, EG₁) 𝓘(ℝ, Matrix (Fin n₁) (Fin n₁) ℝ) ∞ R₁)
    (hR₂ : ContMDiff 𝓘(ℝ, EG₂) 𝓘(ℝ, Matrix (Fin n₂) (Fin n₂) ℝ) ∞ R₂)
    (hRi₁ : Function.Injective R₁) (hRi₂ : Function.Injective R₂)
    (hRθ₁ : ∀ g, (R₁ (θ₁ g) : Matrix (Fin n₁) (Fin n₁) ℝ) =
      (↑((R₁ g)⁻¹) : Matrix (Fin n₁) (Fin n₁) ℝ)ᵀ)
    (hRθ₂ : ∀ g, (R₂ (θ₂ g) : Matrix (Fin n₂) (Fin n₂) ℝ) =
      (↑((R₂ g)⁻¹) : Matrix (Fin n₂) (Fin n₂) ℝ)ᵀ)
    (a₁ : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG₁) G₁)) [a₁.IsCartanSubalgebra]
    [IsTriangularizable ℝ a₁ (GroupLieAlgebra 𝓘(ℝ, EG₁) G₁)]
    (a₂ : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG₂) G₂)) [a₂.IsCartanSubalgebra]
    [IsTriangularizable ℝ a₂ (GroupLieAlgebra 𝓘(ℝ, EG₂) G₂)]
    (ha₁ : ∀ X : a₁, mulAutDifferential θ₁ hs₁ hi₁
      (X : GroupLieAlgebra 𝓘(ℝ, EG₁) G₁) = -(X : GroupLieAlgebra 𝓘(ℝ, EG₁) G₁))
    (ha₂ : ∀ X : a₂, mulAutDifferential θ₂ hs₂ hi₂
      (X : GroupLieAlgebra 𝓘(ℝ, EG₂) G₂) = -(X : GroupLieAlgebra 𝓘(ℝ, EG₂) G₂))
    (hab₁ : ∀ X Y : a₁, ⁅(X : GroupLieAlgebra 𝓘(ℝ, EG₁) G₁),
      (Y : GroupLieAlgebra 𝓘(ℝ, EG₁) G₁)⁆ = 0)
    (hab₂ : ∀ X Y : a₂, ⁅(X : GroupLieAlgebra 𝓘(ℝ, EG₂) G₂),
      (Y : GroupLieAlgebra 𝓘(ℝ, EG₂) G₂)⁆ = 0)
    (φ₂ : a₂.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG₂) G₂)
    (rot₂ : a₂.root → ℝ → cartanFixedSubgroup θ₂)
    (hφ₂ : ∀ α, IsNormalizedRootHom (IG := 𝓘(ℝ, EG₂)) (IC := 𝓘(ℝ, EK₂))
      a₂ (cartanFixedSubgroup θ₂).subtype θ₂ hs₂ hi₂ α (φ₂ α))
    (hrot₂ : ∀ α, IsNormalizedRootRotation (IG := 𝓘(ℝ, EG₂)) (IK := 𝓘(ℝ, EK₂))
      (cartanFixedSubgroup θ₂).subtype (φ₂ α) (rot₂ α))
    (f₂ : a₂.root → RealCoveringGroup.RealSL 2 →* G₂)
    (hf₂ : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG₂) ∞ (f₂ α))
    (hdf₂ : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG₂) (f₂ α) 1 X = φ₂ α (sl2TangentLieEquiv X))
    (H₁ : a₁) (H₂ : a₂)
    (hH₁ : ∀ X : GroupLieAlgebra 𝓘(ℝ, EG₁) G₁,
      ⁅(H₁ : GroupLieAlgebra 𝓘(ℝ, EG₁) G₁), X⁆ = 0 ↔ X ∈ a₁)
    (hreg₂ : ∀ α : a₂.root, α.1 H₂ ≠ 0)
    (B₁ M₁ : Subgroup G₁) (B₂ M₂ : Subgroup G₂)
    (m₁ : B₁ →* M₁) (m₂ : B₂ →* M₂)
    [SimplyConnectedSpace m₁.ker] [LocallyPathConnectedSpace m₁.ker]
    [SimplyConnectedSpace m₂.ker] [LocallyPathConnectedSpace m₂.ker]
    (b₁ : G₁ → B₁) (k₁ : G₁ → cartanFixedSubgroup θ₁)
    (b₂ : G₂ → B₂) (k₂ : G₂ → cartanFixedSubgroup θ₂)
    (hb₁ : Continuous b₁) (hb₂ : Continuous b₂)
    (hBK₁ : ∀ g, (b₁ g : G₁) * (k₁ g : G₁) = g)
    (hBK₂ : ∀ g, (b₂ g : G₂) * (k₂ g : G₂) = g)
    (hm₁ : ∀ g, m₁ (b₁ g) = 1) (hm₂ : ∀ g, m₂ (b₂ g) = 1)
    (honK₁ : ∀ x : cartanFixedSubgroup θ₁, b₁ (x : G₁) = 1)
    (honK₂ : ∀ x : cartanFixedSubgroup θ₂, b₂ (x : G₂) = 1)
    (hB₁ : ∀ g : G₁, g ∈ B₁ ↔ IsCompact (closure (Set.range (fun t : ℝ≥0 ↦
      lieGroupExp (I := 𝓘(ℝ, EG₁)) (-((t : ℝ) • (H₁ : GroupLieAlgebra 𝓘(ℝ, EG₁) G₁))) * g *
        lieGroupExp (I := 𝓘(ℝ, EG₁)) ((t : ℝ) • (H₁ : GroupLieAlgebra 𝓘(ℝ, EG₁) G₁))))))
    (hB₂ : ∀ J : a₂, (∀ α : a₂.root, α.1 J ≠ 0) →
      (∀ α : a₂.root, 0 < α.1 J ↔ 0 < α.1 H₂) →
      ∀ g : G₂, g ∈ B₂ ↔ IsCompact (closure (Set.range (fun t : ℝ≥0 ↦
        lieGroupExp (I := 𝓘(ℝ, EG₂)) (-((t : ℝ) • (J : GroupLieAlgebra 𝓘(ℝ, EG₂) G₂))) * g *
          lieGroupExp (I := 𝓘(ℝ, EG₂)) ((t : ℝ) • (J : GroupLieAlgebra 𝓘(ℝ, EG₂) G₂))))))
    (e₀ : GroupLieAlgebra 𝓘(ℝ, EG₁) G₁ ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG₂) G₂) :
    let I₁ := 𝓘(ℝ, EG₁)
    let I₂ := 𝓘(ℝ, EG₂)
    let G₁₀ := Subgroup.connectedComponentOfOne G₁
    let G₂₀ := Subgroup.connectedComponentOfOne G₂
    let : LocallyConnectedSpace G₁ := ChartedSpace.locallyConnectedSpace EG₁ G₁
    let : LocallyConnectedSpace G₂ := ChartedSpace.locallyConnectedSpace EG₂ G₂
    let : Fact (IsOpen (G₁₀ : Set G₁)) := ⟨isOpen_connectedComponent⟩
    let : Fact (IsOpen (G₂₀ : Set G₂)) := ⟨isOpen_connectedComponent⟩
    ∃ (Y : derivedSeries ℝ (GroupLieAlgebra I₂ G₂) 1)
      (u v : cartanFixedSubgroup θ₂)
      (e : GroupLieAlgebra I₁ G₁ ≃ₗ⁅ℝ⁆ GroupLieAlgebra I₂ G₂),
      lieGroupExp (I := I₂) (Y : GroupLieAlgebra I₂ G₂) ∈ G₂₀ ∧
      u ∈ connectedComponent (1 : cartanFixedSubgroup θ₂) ∧
      v ∈ connectedComponent (1 : cartanFixedSubgroup θ₂) ∧
      (∀ X, e X = LieGroups.lieAdjoint (I := I₂) (v : G₂)
        (LieGroups.lieAdjoint (I := I₂) (u : G₂)
          ((LieGroups.lieAdjointEquiv (I := I₂)
            (lieGroupExp (I := I₂) (Y : GroupLieAlgebra I₂ G₂))).symm (e₀ X)))) ∧
      (∀ X, e (mulAutDifferential θ₁ hs₁ hi₁ X) =
        mulAutDifferential θ₂ hs₂ hi₂ (e X)) ∧
      ∃ hmap : a₁.map e.toLieHom = a₂,
        (∀ α : a₂.root, 0 < α.1 ((e.ofSubalgebras a₁ a₂ hmap) H₁) ↔ 0 < α.1 H₂) ∧
        (∀ α : a₂.root, α.1 ((e.ofSubalgebras a₁ a₂ hmap) H₁) ≠ 0) ∧
        ∃ (r₁ : GroupLieAlgebra I₁ G₁₀ ≃ₗ⁅ℝ⁆ GroupLieAlgebra I₁ G₁)
          (r₂ : GroupLieAlgebra I₂ G₂₀ ≃ₗ⁅ℝ⁆ GroupLieAlgebra I₂ G₂),
          (∀ X, r₁ X = LieGroups.homLieDifferential (I := I₁) (J := I₁) G₁₀.subtype X) ∧
          (∀ X, r₂ X = LieGroups.homLieDifferential (I := I₂) (J := I₂) G₂₀.subtype X) ∧
          let e₁₀ := r₁.trans (e.trans r₂.symm)
          ∃ A : LieGroups.LieHomomorphismGraphIntegration e₁₀.toLieHom,
            let IA := 𝓘(ℝ, LieGroups.lieSubalgebraModelSubmodule
              (LieGroups.lieHomomorphismGraph e₁₀.toLieHom))
            let P₁ := G₁₀.subtype.comp A.sourceHom
            let P₂ := G₂₀.subtype.comp A.targetHom
            IsCoveringMap (A.sourceHom : A.Carrier → G₁₀) ∧
            IsCoveringMap (A.targetHom : A.Carrier → G₂₀) ∧
            Function.Surjective A.sourceHom ∧ Function.Surjective A.targetHom ∧
            Finite P₁.ker ∧ Finite P₂.ker ∧
            P₁.ker ≤ Subgroup.center A.Carrier ∧ P₂.ker ≤ Subgroup.center A.Carrier ∧
            IsCoveringMap (P₁ : A.Carrier → G₁) ∧ IsCoveringMap (P₂ : A.Carrier → G₂) ∧
            IsLocalDiffeomorph IA I₁ ∞ P₁ ∧ IsLocalDiffeomorph IA I₂ ∞ P₂ ∧
            IsProperMap (P₁ : A.Carrier → G₁) ∧ IsProperMap (P₂ : A.Carrier → G₂) ∧
            P₁.range = G₁₀ ∧ P₂.range = G₂₀ ∧
            Function.Bijective (LieGroups.homLieDifferential (I := IA) (J := I₁) P₁) ∧
            Function.Bijective (LieGroups.homLieDifferential (I := IA) (J := I₂) P₂) ∧
            (∀ X, e (LieGroups.homLieDifferential (I := IA) (J := I₁) P₁ X) =
              LieGroups.homLieDifferential (I := IA) (J := I₂) P₂ X) ∧
            (cartanFixedSubgroup θ₁).comap P₁ = (cartanFixedSubgroup θ₂).comap P₂ ∧
            B₁.comap P₁ = B₂.comap P₂ ∧
            a₁.comap (LieGroups.homLieHom P₁
              (show ContMDiff IA I₁ ∞ P₁ from
                (TauCeti.isLocalDiffeomorph_subtype_val
                  (U := (⟨(G₁₀ : Set G₁), isOpen_connectedComponent⟩ :
                    TopologicalSpace.Opens G₁))).contMDiff.comp A.contMDiff_sourceHom)) =
              a₂.comap (LieGroups.homLieHom P₂
                (show ContMDiff IA I₂ ∞ P₂ from
                  (TauCeti.isLocalDiffeomorph_subtype_val
                    (U := (⟨(G₂₀ : Set G₂), isOpen_connectedComponent⟩ :
                      TopologicalSpace.Opens G₂))).contMDiff.comp A.contMDiff_targetHom)) := by
  dsimp only
  let I₁ := 𝓘(ℝ, EG₁)
  let I₂ := 𝓘(ℝ, EG₂)
  let L₁ := GroupLieAlgebra I₁ G₁
  let L₂ := GroupLieAlgebra I₂ G₂
  let G₁₀ := Subgroup.connectedComponentOfOne G₁
  let G₂₀ := Subgroup.connectedComponentOfOne G₂
  let : CompleteSpace EG₁ := FiniteDimensional.complete ℝ EG₁
  let : CompleteSpace EG₂ := FiniteDimensional.complete ℝ EG₂
  let : CompleteSpace EK₁ := FiniteDimensional.complete ℝ EK₁
  let : CompleteSpace EK₂ := FiniteDimensional.complete ℝ EK₂
  let : FiniteDimensional ℝ L₁ := inferInstanceAs (FiniteDimensional ℝ EG₁)
  let : FiniteDimensional ℝ L₂ := inferInstanceAs (FiniteDimensional ℝ EG₂)
  let : LocallyConnectedSpace G₁ := ChartedSpace.locallyConnectedSpace EG₁ G₁
  let : LocallyConnectedSpace G₂ := ChartedSpace.locallyConnectedSpace EG₂ G₂
  let : Fact (IsOpen (G₁₀ : Set G₁)) := ⟨isOpen_connectedComponent⟩
  let : Fact (IsOpen (G₂₀ : Set G₂)) := ⟨isOpen_connectedComponent⟩
  have hpos₁ : (cartanForm (derivedLieEquiv (mulAutDifferential θ₁ hs₁ hi₁))).toQuadraticMap.PosDef :=
    posDef_derived_cartanForm_of_faithful_group θ₁ hs₁ hi₁ R₁ hRi₁ hR₁.continuous hRθ₁
  have hpos₂ : (cartanForm (derivedLieEquiv (mulAutDifferential θ₂ hs₂ hi₂))).toQuadraticMap.PosDef :=
    posDef_derived_cartanForm_of_faithful_group θ₂ hs₂ hi₂ R₂ hRi₂ hR₂.continuous hRθ₂
  let : HasCentralRadical ℝ L₁ :=
    hasCentralRadical_of_posDef_derived_cartanForm (mulAutDifferential θ₁ hs₁ hi₁) hpos₁
  let : HasCentralRadical ℝ L₂ :=
    hasCentralRadical_of_posDef_derived_cartanForm (mulAutDifferential θ₂ hs₂ hi₂) hpos₂
  obtain ⟨Y, u, e₁, hY, hu, he₁, hθe₁, hmap₁⟩ :=
    exists_original_localLieEquiv_matching_cartan θ₂ hs₂ hi₂ hinv₂ R₂ hR₂ hRi₂ hRθ₂
      (mulAutDifferential θ₁ hs₁ hi₁) (mfderiv_one_involutive θ₁ hs₁ hinv₁)
      hpos₁ a₁ a₂ ha₁ ha₂ hab₁ hab₂ e₀
  obtain ⟨v, e, hv, he, hθe, hmap, hsign, hreg⟩ :=
    exists_original_compact_corrected_positive_cartan_equivalence θ₂ hs₂ hi₂
      R₂ hR₂ hRi₂ hRθ₂ (mulAutDifferential θ₁ hs₁ hi₁) a₁ a₂ ha₂ hab₂
      φ₂ rot₂ hφ₂ hrot₂ f₂ hf₂ hdf₂ e₁ hmap₁ hθe₁ H₁ hH₁ H₂ hreg₂
  obtain ⟨r₁, r₂, hr₁, hr₂, A, hloc₁, hloc₂, hsurj₁, hsurj₂,
      hcov₁, hcov₂, hz₁, hz₂, hfinite₁, hfinite₂, hpair, hgraph⟩ :=
    exists_original_cartan_identityComponents_finite_common_cover n₁ n₂
      θ₁ θ₂ hs₁ hs₂ R₁ R₂ hR₁ hR₂ hRi₁ hRi₂ hRθ₁ hRθ₂ a₁ a₂ ha₁ ha₂ e
  let e₁₀ := r₁.trans (e.trans r₂.symm)
  let VA := LieGroups.lieSubalgebraModelSubmodule
    (LieGroups.lieHomomorphismGraph e₁₀.toLieHom)
  let IA := 𝓘(ℝ, VA)
  let : IsTopologicalGroup A.Carrier := topologicalGroup_of_lieGroup IA ∞
  let : CompleteSpace VA := FiniteDimensional.complete ℝ VA
  let P₁ := G₁₀.subtype.comp A.sourceHom
  let P₂ := G₂₀.subtype.comp A.targetHom
  obtain ⟨hPcov₁, hPloc₁, hproper₁, hker₁, hPfin₁, hrange₁, hd₁, hchain₁⟩ :=
    identityComponent_covering_ambient_properties A.sourceHom hcov₁ hsurj₁ hloc₁ hfinite₁
  obtain ⟨hPcov₂, hPloc₂, hproper₂, hker₂, hPfin₂, hrange₂, hd₂, hchain₂⟩ :=
    identityComponent_covering_ambient_properties A.targetHom hcov₂ hsurj₂ hloc₂ hfinite₂
  let : Finite P₁.ker := hPfin₁
  let : Finite P₂.ker := hPfin₂
  have hproj₁ (X : GroupLieAlgebra IA A.Carrier) :
      LieGroups.homLieDifferential (I := IA) (J := I₁) P₁ X =
        r₁ (LieGroups.homLieDifferential (I := IA) (J := I₁) A.sourceHom X) := by
    have h := congrArg (fun D ↦ D X) hchain₁
    exact h.trans (hr₁ _).symm
  have hproj₂ (X : GroupLieAlgebra IA A.Carrier) :
      LieGroups.homLieDifferential (I := IA) (J := I₂) P₂ X =
        r₂ (LieGroups.homLieDifferential (I := IA) (J := I₂) A.targetHom X) := by
    have h := congrArg (fun D ↦ D X) hchain₂
    exact h.trans (hr₂ _).symm
  have hrel (X : GroupLieAlgebra IA A.Carrier) :
      e (LieGroups.homLieDifferential (I := IA) (J := I₁) P₁ X) =
        LieGroups.homLieDifferential (I := IA) (J := I₂) P₂ X := by
    rw [hproj₁, hproj₂]
    exact (hgraph X).symm
  have hcompact := cartanFixedPreimages_eq_of_original_factors_and_intertwining
    P₁ P₂ hPcov₁ hPcov₂ hPloc₁ hPloc₂ θ₁ θ₂ hs₁ hi₁ hs₂ hi₂ hK₁ hK₂
      B₁ M₁ B₂ M₂ m₁ m₂ b₁ k₁ b₂ k₂ hb₁ hb₂ hBK₁ hBK₂ hm₁ hm₂ honK₁ honK₂
      e (fun X ↦ (hrel X).symm) hθe
  let J := (e.ofSubalgebras a₁ a₂ hmap) H₁
  have hB₂J := hB₂ J hreg hsign
  obtain ⟨Hhat, hHhat⟩ := hd₁.2 (H₁ : L₁)
  have hHhat₂ : LieGroups.homLieDifferential (I := IA) (J := I₂) P₂ Hhat = (J : L₂) := by
    rw [← hrel, hHhat]
    rfl
  have hborel : B₁.comap P₁ = B₂.comap P₂ :=
    subgroupPreimages_eq_of_proper_contraction_criteria P₁ P₂ hproper₁ hproper₂
      hPloc₁.contMDiff hPloc₂.contMDiff Hhat B₁ B₂
      (by rw [hHhat]; exact hB₁) (by rw [hHhat₂]; exact hB₂J)
  have hcartan := commonCartan_inverseImages_eq
    (LieGroups.homLieHom P₁ hPloc₁.contMDiff) (LieGroups.homLieHom P₂ hPloc₂.contMDiff)
      e hrel a₁ a₂ hmap
  refine ⟨Y, u, v, e, hY, hu, hv, ?_, hθe, hmap, hsign, hreg,
    r₁, r₂, hr₁, hr₂, A, hcov₁, hcov₂, hsurj₁, hsurj₂,
    hPfin₁, hPfin₂, ?_, ?_, hPcov₁, hPcov₂, hPloc₁, hPloc₂,
    hproper₁, hproper₂, hrange₁, hrange₂, hd₁, hd₂, hrel,
    hcompact, hborel, hcartan⟩
  · intro X
    rw [he, he₁]
  · rw [hker₁]
    exact hz₁
  · rw [hker₂]
    exact hz₂

end Langlands.RealCoveringGroups
