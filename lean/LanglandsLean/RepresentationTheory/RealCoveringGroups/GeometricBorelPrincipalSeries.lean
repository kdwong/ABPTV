import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelProductFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComponentPrincipalSeriesRestriction

/-!
# Principal-series restriction for the original geometric Borel

One choice of the original finite Cartan retraction and smooth split logarithm
occurs together with the global smooth Borel and compact factors. The inducing
action restricts to the original compact Cartan representation. The compact
Cartan component and character conclusions give restriction to the actual
identity component with trivial finite part at the original parameter.

The multiplicative notation on the additive torus tangent coordinates
expresses the additive split logarithm as a group homomorphism.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite Topology TauCeti
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] kernelOver kernelGrpObj kernelTopology kernelSmooth kernelCharts
  kernelLieGroup kernelT2 kernelMinSmoothness kernelFiniteDimensional

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)
local notation "S₂" => RealCoveringGroup.RealSL 2
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ × ℝ)

local instance geometricBorelPrincipalPointTopologicalGroup (A : Grp (Over S)) [IsAffine A.X.left] [Smooth A.X.hom] :
    IsTopologicalGroup (pt ⟶ A.X) := topologicalGroup_of_lieGroup (Chart A) ∞

local instance geometricBorelPrincipalAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

set_option maxHeartbeats 1200000 in
/-- The original geometric Borel has normalized inducing maps, smooth global
factors, and principal-series restriction for the same witnesses. The
compact Cartan retraction identifies the compact inducing action with the
prescribed scalar representation. The component and character hypotheses
are the original conclusions of the compact Cartan comparison.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_geometricBorel_principalSeries_identityComponent_equiv
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    [HasCentralRadical ℝ (Tangent G)]
    (B T : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (hBclosed : IsClosedSubgroupScheme G B)
    [Smooth (B : Grp (Over S)).X.hom] [GeometricallyConnected (B : Grp (Over S)).X.hom]
    (hT : IsClosedSubgroupScheme G T) (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (hTB : T ≤ B) :
    let A := (T : Grp (Over S))
    let Q := subgroupSchemePoints G B pt
    let : IsClosedImmersion T.arrow.hom.hom.left := hT
    let : IsClosedImmersion B.arrow.hom.hom.left := hBclosed
    let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : Smooth A.X.hom := hSplit.smooth
    ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a (Tangent G)],
      (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
        (show (pt ⟶ A.X) →* (pt ⟶ G.X) from
          ((yonedaGrp.map T.arrow).app (op pt)).hom)).toLinearMap.range = a.toSubmodule →
      ∀ (f : a.root → S₂ →* (pt ⟶ G.X))
        (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent G),
        (∀ α, ContMDiff I₂ (Chart G) ∞ (f α)) → (∀ α, f α ≠ 1) →
        (∀ α (X : GroupLieAlgebra I₂ S₂),
          LieGroups.homLieDifferential (I := I₂) (J := Chart G) (f α) X =
            φ α (sl2TangentLieEquiv X)) →
        (∀ α, φ α sl2E ∈ rootSpace a (α.1 : a → ℝ)) →
        (∀ α, φ α sl2F ∈ rootSpace a (-(α.1 : a → ℝ))) →
        ∀ (ϑ : G ⟶ G) (_hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (pt ⟶ G.X))
          (_hreal : ∀ x, θ x = x ≫ ϑ.hom.hom),
          @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
            {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z} →
          borelThetaIntersection θ Q = subgroupSchemePoints G T pt →
          (∀ g : pt ⟶ G.X, ∃ x : compactCartanIntersection θ Q,
            (x : pt ⟶ G.X) ∈ connectedComponent g) →
          ∀ {EG EB EK : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
            [CompleteSpace EG] [FiniteDimensional ℝ EG]
            [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
            [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
            [ChartedSpace EG (pt ⟶ G.X)] [LieGroup 𝓘(ℝ, EG) ∞ (pt ⟶ G.X)]
            [ChartedSpace EB Q] [LieGroup 𝓘(ℝ, EB) ∞ Q]
            [ChartedSpace EK (cartanFixedSubgroup θ)]
            [LieGroup 𝓘(ℝ, EK) ∞ (cartanFixedSubgroup θ)],
            let M := compactCartanIntersection θ Q
            let iM : M →* Q := Subgroup.inclusion
              ((compactCartanIntersection_eq θ Q).le.trans inf_le_left)
            ∃ m : Q →* M,
              ∃ logA : Q →* Multiplicative (Model A),
              Continuous m ∧ ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, Model A) ∞
                (fun y ↦ (logA y).toAdd) ∧
              (∀ y : Q, (y : pt ⟶ G.X) ∈
                Subgroup.connectedComponentOfOne (pt ⟶ G.X) →
                  (m y : pt ⟶ G.X) ∈
                    Subgroup.connectedComponentOfOne (pt ⟶ G.X)) ∧
              (∀ x : M, m (iM x) = x) ∧
              ∃ b : (pt ⟶ G.X) → Q,
                ∃ k : (pt ⟶ G.X) → cartanFixedSubgroup θ,
                  ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b ∧
                  ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k ∧
                  (∀ g, (b g : pt ⟶ G.X) * (k g : pt ⟶ G.X) = g ∧ m (b g) = 1 ∧
                    (b g : pt ⟶ G.X) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X) ∧
                    ((k g : pt ⟶ G.X) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X) ↔
                      g ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X))) ∧
                  (∀ x : cartanFixedSubgroup θ, b x = 1 ∧ k x = x) ∧
                  (∀ (δ : Representation ℂ M ℂ)
                    (positiveRoots : Finset (Model A →ₗ[ℝ] ℝ)) (ν : Model A →ₗ[ℝ] ℂ),
                    (normalizedInducingRepresentation m logA δ positiveRoots ν).comp iM = δ) ∧
                  ∀ (δ : Representation ℂ M ℂ),
                    (∀ x : M, (x : pt ⟶ G.X) ∈
                      Subgroup.connectedComponentOfOne (pt ⟶ G.X) → δ x = 1) →
                    ∀ (positiveRoots : Finset (Model A →ₗ[ℝ] ℝ)) (ν : Model A →ₗ[ℝ] ℂ),
                      HasNormalizedPrincipalSeriesIdentityComponentRestriction
                        (E := EG) Q (cartanFixedSubgroup θ) M m logA δ positiveRoots ν := by
  dsimp only
  let A := (T : Grp (Over S))
  let Q := subgroupSchemePoints G B pt
  let : IsClosedImmersion T.arrow.hom.hom.left := hT
  let : IsClosedImmersion B.arrow.hom.hom.left := hBclosed
  let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : Smooth A.X.hom := hSplit.smooth
  let : Smooth (G.X.left ↘ S) := inferInstanceAs (Smooth G.X.hom)
  let : GeometricallyConnected (G.X.left ↘ S) :=
    inferInstanceAs (GeometricallyConnected G.X.hom)
  intro a _ _ ha f φ hf hfn hφ hE hF ϑ hϑ θ hreal hc hA hMmeet EG EB EK
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  let K := cartanFixedSubgroup θ
  let M := compactCartanIntersection θ Q
  have hMB : M ≤ Q := (compactCartanIntersection_eq θ Q).le.trans inf_le_left
  let iM : M →* Q := Subgroup.inclusion hMB
  let : CompactSpace K :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hreal hc
  obtain ⟨m, logA, hmc, hlogs, hmcomp, hret, b, k, hbs, hks, hbk, honK⟩ :=
    exists_geometricBorel_smooth_product_factors_with_cartan_retraction
      B T hB hBclosed hT hSplit hTB a ha f φ hf hfn hφ hE hF ϑ hϑ θ hreal hc hA
        (EB := EB) (EK := EK)
  have hid : ContMDiff 𝓘(ℝ, EG) (Chart G) ∞
      (MonoidHom.id (pt ⟶ G.X)) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom
      (MonoidHom.id (pt ⟶ G.X)) continuous_id
  have hbPrescribed : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b := hbs.comp hid
  have hkPrescribed : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k := hks.comp hid
  have hsq : ∀ x : M, x ^ 2 = 1 :=
    (compactCartanIntersection_finite_and_sq_eq_one G T hT hSplit θ Q hA).2
  have hmi : m.comp iM = MonoidHom.id M := by
    apply MonoidHom.ext
    exact hret
  have hcompact (δ : Representation ℂ M ℂ)
      (positiveRoots : Finset (Model A →ₗ[ℝ] ℝ)) (ν : Model A →ₗ[ℝ] ℂ) :
      (normalizedInducingRepresentation m logA δ positiveRoots ν).comp iM = δ := by
    simpa only [hmi, MonoidHom.comp_id] using
      normalizedInducingRepresentation_comp_of_sq_eq_one m logA δ positiveRoots ν iM hsq
  refine ⟨m, logA, hmc, hlogs, hmcomp, hret, b, k, hbPrescribed, hkPrescribed,
    hbk, honK, hcompact, ?_⟩
  intro δ hδ positiveRoots ν
  exact hasNormalizedPrincipalSeriesIdentityComponentRestriction_of_cartan_components
    (E := EG) Q K M hMB hMmeet m hmcomp logA δ hδ positiveRoots ν

end Langlands.RealCoveringGroups
