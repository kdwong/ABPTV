import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalRankOneCompactClassification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalRankOne
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalFullPairedCompactProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GenuinePeriodicHalfIntegralWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactMultiplicityWeylAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCharacterDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TrivialSphericalPetiteType
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixInverseTransposeDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationProductPeriods
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRankOneAdjointRotation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalQuarterReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactNormalizerImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicEndpointParity
import Mathlib.RepresentationTheory.Irreducible

/-! Rank-one compact weights and original contravariant multiplicities.

Full unverified draft. The final original algebraic application constructs
the nonlinear full turn and the actual quarter-turn Weyl comparison and
retains all four compact characters and both original inducing signs.
-/

noncomputable section

open Representation
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold Topology Classical Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option autoImplicit false

attribute [local instance] rankOneFDRepRealModule rankOneFDRepScalarTower

section OriginalAlgebraicRankOneApplication

open _root_.AlgebraicGeometry CategoryTheory Opposite LieAlgebra LieModule Matrix
open _root_.AlgebraicGeometry.Scheme
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj Matrix.Norms.Operator

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity originalRealLieSimplicityAlgClosure
  LieRing.ofAssociativeRing

local notation "ℝₐ" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E[" Y "]" => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "I[" Y "]" => 𝓘(ℝ, E[Y])
local notation "Lie[" Y "]" => GroupLieAlgebra I[Y] (Sℝ ⟶ Grp.X Y)

variable (G : Grp (Over (Spec ℝₐ))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom] [IsKilling ℝ Lie[G]] [LieAlgebra.IsSimple ℝ Lie[G]]

local instance rankOneAlgebraicApplicationFinite : FiniteDimensional ℝ Lie[G] :=
  inferInstanceAs (FiniteDimensional ℝ E[G])
local instance rankOneAlgebraicApplicationTopologicalGroup : IsTopologicalGroup (Sℝ ⟶ G.X) :=
  topologicalGroup_of_lieGroup I[G] ∞

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [ConnectedSpace E] [T2Space E]
  (C : RealCoveringGroup.AlgebraicDoubleCover (Sℝ ⟶ G.X) E)
  (hp : IsCoveringMap (C.proj : E → (Sℝ ⟶ G.X)))
  (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
  (θ : MulAut (Sℝ ⟶ G.X)) (hθ : ∀ y, θ y = y ≫ ϑ.hom.hom)
  (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
    {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
  (hs : ContMDiff I[G] I[G] ∞ θ) (hi : ContMDiff I[G] I[G] ∞ θ.symm)
  (B : Subgroup (Sℝ ⟶ G.X))

variable {nA nK : ℕ}
  [ChartedSpace (Fin nA → ℝ) (borelThetaIntersection θ B)]
  [LieGroup 𝓘(ℝ, Fin nA → ℝ) ∞ (borelThetaIntersection θ B)]
  [ChartedSpace (Fin nK → ℝ) (C.preimage (cartanFixedSubgroup θ))]
  [LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ (C.preimage (cartanFixedSubgroup θ))]
  [CompactSpace (C.preimage (cartanFixedSubgroup θ))]

local notation "IK" => 𝓘(ℝ, Fin nK → ℝ)
local notation "IA" => 𝓘(ℝ, Fin nA → ℝ)
local notation "A₀" => borelThetaIntersection θ B
local notation "K₀" => cartanFixedSubgroup θ
local notation "M₀" => compactCartanIntersection θ B
local notation "K̃" => C.preimage K₀
local notation "M̃" => C.preimage M₀
local notation "Ñ" => (K̃ ⊓ Subgroup.normalizer (C.preimage A₀ : Set E) : Subgroup E)
local notation "D̃" => (C.preimage A₀).subgroupOf Ñ

include hp hϑ hθ hc in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 12000000 in
/-- The full original rank-one case of Lemma 12.10. The original algebraic
hypotheses construct the nonlinear period and actual Weyl comparison.
All four compact characters, both inducing signs, actual nonzero Cartan
occurrences, zero multiplicities, and both full Weyl characters are retained.

Blueprint: unitary_shimura.type_b_rank_one_genuine_petite_table
-/
theorem exists_typeBRankOneOriginalTable_of_algebraic_group
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec ℝₐ))))
    (hA : A₀ = subgroupSchemePoints G P Sℝ)
    {n₀ : ℕ} [ChartedSpace (Fin n₀ → ℝ) K₀]
    [LieGroup 𝓘(ℝ, Fin n₀ → ℝ) ∞ K₀]
    (hK : ContMDiff 𝓘(ℝ, Fin n₀ → ℝ) I[G] ∞ (K₀).subtype)
    (a : LieSubalgebra ℝ Lie[G]) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Lie[G]]
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Lie[G])
    (rot : a.root → ℝ → K̃)
    (hR : IsNormalizedRootFamily (IG := I[G]) («IK» := IK) («IA» := IA)
      C B K₀ M₀ θ hs hi a φ rot)
    (hproj : ContMDiff IK I[G] ∞ (C.proj.comp (K̃).subtype))
    (hCartan : IsCartanInvolution (mulAutDifferential θ hs hi))
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : Lie[G]) = -(X : Lie[G]))
    (f : a.root → RealCoveringGroup.RealSL 2 →* (Sℝ ⟶ G.X))
    (hf : ∀ β, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I[G] ∞ (f β))
    (hdf : ∀ β (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I[G] (f β) 1 X = φ β (sl2TangentLieEquiv X))
    (eB : LieAlgebra.Orthogonal.typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ Lie[G]) :
    (
    let T₀ := (P : Grp (Over (Spec ℝₐ)));
    let : IsClosedImmersion P.arrow.hom.hom.left := hP;
    let : IsAffine T₀.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left;
    let : Smooth T₀.X.hom := hT.smooth;
    let : P.arrow.hom.hom.left.IsOver (Spec ℝₐ) := ⟨Over.w P.arrow.hom.hom⟩;
    ∀ (eA : Lie[T₀] ≃ₗ[ℝ] a)
      (heA : let t : (Sℝ ⟶ T₀.X) →* (Sℝ ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op Sℝ)).hom;
        ∀ X, (eA X : Lie[G]) = LieGroups.homLieDifferential (I := I[T₀]) (J := I[G]) t X)
      (χ : a.root → CharacterGroup ℝₐ T₀)
      (hχ : ∀ β, IsAlgebraicAdjointWeight G.X.left T₀.X.left P.arrow.hom.hom.left
        (χ β) (φ β sl2E))
      (hχd : ∀ β X, characterTangentFunctional T₀ (χ β) X = β.1 (eA X))
      (κ : a.root → CocharacterGroup ℝₐ T₀)
      (hκd : ∀ β, eA (mfderiv 𝓘(ℝ, ℝ) I[T₀] (cocharacterRealMap (κ β))
        (1 : ℝˣ) (1 : ℝ)) = IsKilling.coroot β.1),
      ∃ (α : a.root) (q : a.root → Ñ)
        (w : (Ñ ⧸ D̃) ≃* (IsKilling.rootSystem a).weylGroup),
        (∀ β, (q β : E) = (rot β (Real.pi / 2) : E)) ∧
        (∀ β, w (QuotientGroup.mk (q β)) = RootPairing.weylGroup.ofIdx (IsKilling.rootSystem a) β) ∧
        (∀ β, (rot β (2 * Real.pi) : E) = C.z) ∧
        ∃ (sgn : (Ñ ⧸ D̃) →* ℂˣ) (χ : ℤ → Representation ℂ K̃ ℂ),
          (sgn (QuotientGroup.mk (q α)) : ℂ) = -1 ∧
          (∀ m t v, χ m (rot α t) v = typeBRankOnePhase m t • v) ∧
          (∀ m, IsTypeBRankOnePetiteDoubledWeight m →
            Representation.IsIrreducible (χ m) ∧ (preimageCover C K₀).IsGenuine (χ m) ∧
            ∃ hχ : IsSmoothFiniteRepresentation (I := IK) inferInstance (χ m),
              HasRepresentationLevelAtMost inferInstance (χ m) hχ (compactRootVectors hR) 2) ∧
          (∀ m₀ : ℤ, (m₀ = -1 ∨ m₀ = 1) →
            IsPseudosphericalMType hR ((χ m₀).comp (coveredCartanInclusion hR)) ∧
              (preimageCover C M₀).IsGenuine ((χ m₀).comp (coveredCartanInclusion hR))) ∧
          (∀ (τ : FDRep ℂ K̃) (hiτ : Representation.IsIrreducible τ.ρ)
            (hsτ : IsSmoothFiniteRepresentation (I := IK) inferInstance τ.ρ)
            (hgτ : (preimageCover C K₀).IsGenuine τ.ρ),
            HasRepresentationLevelAtMost inferInstance τ.ρ hsτ (compactRootVectors hR) 2 →
            ∃! m : ℤ, IsTypeBRankOnePetiteDoubledWeight m ∧ Nonempty (Representation.Equiv τ.ρ (χ m))) ∧
          ∀ (δ : FDRep ℂ M̃) (hps : IsPseudosphericalMType hR δ.ρ)
            (hgδ : (preimageCover C M₀).IsGenuine δ.ρ),
            ∃ (m₀ : ℤ) (eδ : δ ≃ₗ[ℂ] ℂ) (μ₀ : Representation ℂ K̃ δ)
              (hsμ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ₀)
              (hδ : μ₀.comp (coveredCartanInclusion hR) = δ.ρ),
              (m₀ = -1 ∨ m₀ = 1) ∧ Representation.IsIrreducible μ₀ ∧ (preimageCover C K₀).IsGenuine μ₀ ∧
              HasRepresentationLevelAtMost inferInstance μ₀ hsμ (compactRootVectors hR) (1 / 2) ∧
              ∀ m, IsTypeBRankOnePetiteDoubledWeight m →
                ((∃ T : CompactMultiplicity (C.preimage A₀) K̃ δ.ρ (χ m), T ≠ 0) ↔
                  ∃ k : ℤ, m - m₀ = 4 * k) ∧
                Module.finrank ℂ (CompactMultiplicity (C.preimage A₀) K̃ δ.ρ (χ m)) =
                  (if ∃ k : ℤ, m - m₀ = 4 * k then 1 else 0) ∧
                ((∃ k : ℤ, m - m₀ = 4 * k) →
                  Nonempty (Representation.Equiv
                    (compactMultiplicityRepresentation («μ» := χ m) hδ)
                    (scalarCharacterTwist (if m = m₀ then 1 else sgn)
                      (Representation.trivial ℂ (Ñ ⧸ D̃) ℂ))))
    ) := by
  classical
  intro T₀ _ _ _ _ eA heA χ hχ hχd κ hκd
  letI : ConnectedSpace (Sℝ ⟶ G.X) := C.surjective.connectedSpace hp.continuous
  letI : Smooth (G.X.left ↘ Spec ℝₐ) := inferInstanceAs (Smooth G.X.hom)
  letI : GeometricallyConnected (G.X.left ↘ Spec ℝₐ) :=
    inferInstanceAs (GeometricallyConnected G.X.hom)
  letI : ConnectedSpace K̃ :=
    connectedSpace_preimage_cartanFixedSubgroup_of_compact_realForm G ϑ hϑ θ hθ hc C hp
  letI : ConnectedSpace K₀ := (preimageCover C K₀).surjective.connectedSpace
    (preimage_proj_isCoveringMap C K₀ hp).continuous
  letI : CompactSpace K₀ := cartanFixedSubgroup_compactSpace_of_compact_realForm
    G.X.left ϑ.hom.hom θ hθ hc
  letI : IsKilling ℝ (LieAlgebra.Orthogonal.typeB (Fin 1) ℝ) := isKilling_of_equiv eB.symm
  let t : (Sℝ ⟶ T₀.X) →* (Sℝ ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op Sℝ)).hom
  have ht : (LieGroups.homLieDifferential (I := I[T₀]) (J := I[G]) t).toLinearMap.range =
      a.toSubmodule := by
    ext X
    constructor
    · rintro ⟨Y, rfl⟩
      exact heA Y ▸ (eA Y).property
    · intro hX
      obtain ⟨Y, hY⟩ := eA.surjective ⟨X, hX⟩
      exact ⟨Y, (heA Y).symm.trans (congrArg Subtype.val hY)⟩
  obtain ⟨F, hF, d, x, u, c, _, hd, hθd, hx, hu, hcs, _, hblock, hmem₀, hdir₀⟩ :=
    exists_typeB_original_full_paired_compact_projection G ϑ hϑ θ hθ hc hs hi hK P hP hT
      (by decide : 0 < 1) eB a ha ht
  have hmem (g : Sℝ ⟶ G.X) : g ∈ A₀ ↔
      (F g : Matrix ((Unit ⊕ Fin 1) ⊕ Fin 1) ((Unit ⊕ Fin 1) ⊕ Fin 1) ℝ) ∈
        orthogonalSplitCartanMatrices Function.Embedding.inr := by
    rw [hA]
    exact hmem₀ g
  have hdir (s : Fin 1 → ℝ) : ∃ g : A₀,
      (F g.val : Matrix ((Unit ⊕ Fin 1) ⊕ Fin 1) ((Unit ⊕ Fin 1) ⊕ Fin 1) ℝ).toBlocks₁₂ =
        orthogonalProductSplitDiagonal Function.Embedding.inr s := by
    obtain ⟨g, hg⟩ := hdir₀ s
    exact ⟨⟨g.val, by rw [hA]; exact g.property⟩, hg⟩
  obtain ⟨q, w, hq, hw⟩ := exists_typeBRankOne_originalQuarterComparison_of_matrix_coordinates
    C θ hs hi B a φ rot hR hproj ha F hF d hd x hx u hu c hcs hblock hmem hdir
  obtain ⟨b, _, hroots⟩ := exists_rootSetB_of_typeB_pairedRootWeights a x u hu
  have hroot : b (0 : Fin 1) ∈ Set.range (IsKilling.rootSystem a).root := by
    rw [hroots]
    exact Or.inl ⟨0, 1, Or.inl rfl, (one_smul ℝ _).symm⟩
  obtain ⟨α, _⟩ := hroot
  obtain ⟨_, hnotG2, hG2⟩ := prescribedRootElements_sq_criterion_of_algebraic_cartan
    G P hP hT ϑ hϑ hθ hc hA eA heA hp hR hproj hCartan ha χ hχ hχd κ hκd f hf hdf
  have hperiod (β : a.root) : (rot β (2 * Real.pi) : E) = C.z := by
    have Hturn : (rot β (2 * Real.pi) : E) = (rot β Real.pi : E)^2 := by
      simpa only [← two_mul, pow_two, Subgroup.coe_mul] using congrArg (fun k : K̃ ↦ (k : E))
        ((hR.2.2.2.2.2 β).2.1.2.2.1 Real.pi Real.pi)
    rw [Hturn]
    by_cases H : (IsKilling.rootSystem a).IsG2
    · exact hG2 H β
    · have Hnot := ((IsKilling.rootSystem a).not_isG2_iff_isNotG2).mp H
      apply (hnotG2 Hnot β).mpr
      intro β'
      exact le_of_eq (typeBRankOne_original_rootLength_eq C θ hs hi B a φ rot hR eB β' β)
  have hAcomm (g h : A₀) : Commute (g : Sℝ ⟶ G.X) (h : Sℝ ⟶ G.X) := by
    have hrange : A₀ = t.range := hA
    obtain ⟨g₀, hg₀⟩ := (show (g : Sℝ ⟶ G.X) ∈ t.range from hrange ▸ g.property)
    obtain ⟨h₀, hh₀⟩ := (show (h : Sℝ ⟶ G.X) ∈ t.range from hrange ▸ h.property)
    rw [← hg₀, ← hh₀]
    exact (show Commute g₀ h₀ from realPoints_mul_comm T₀ hT g₀ h₀).map t
  have Htable := typeBRankOne_originalTable_of_quarterComparison C θ hs hi B a φ rot hR
    f hf hdf eB hp hproj α (hperiod α) hAcomm ha q hq w hw
  exact ⟨α, q, w, hq, hw, hperiod, Htable⟩

end OriginalAlgebraicRankOneApplication

end Langlands.RealCoveringGroups
