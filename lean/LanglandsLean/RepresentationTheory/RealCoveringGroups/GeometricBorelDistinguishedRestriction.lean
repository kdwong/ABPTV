import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ScalarDistinguishedRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComponentCharacterExtension

/-!
# Distinguished restriction for the original geometric Borel

The original finite Cartan character, trivial on the ambient identity
component, extends to the original compact subgroup through the component
quotient. The same geometric inducing maps give explicit principal-series
and distinguished-constituent restriction, with the actual inclusion
differential and the distinguished unitarity comparison at every parameter.
-/

/-!
## Conversion glossary

`Multiplicative (Model A)` writes the additive split logarithm in the
canonical torus tangent coordinates as a multiplicative group homomorphism.
Its underlying additive value enters the normalized inducing exponential.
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

local instance geometricBorelDistinguishedPointTopologicalGroup (A : Grp (Over S)) [IsAffine A.X.left] [Smooth A.X.hom] :
    IsTopologicalGroup (pt ⟶ A.X) := topologicalGroup_of_lieGroup (Chart A) ∞

local instance geometricBorelDistinguishedAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

set_option maxHeartbeats 4000000 in
/-- For every original scalar Cartan representation trivial on its
intersection with the identity component, the same geometric Borel maps give
full spherical distinguished restriction. The compact extension is chosen
once, independently of the inducing parameter and positive-root half-sum.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_geometricBorel_distinguished_principalSeries_restriction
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
                    ∃ mu : Representation ℂ (cartanFixedSubgroup θ) ℂ,
                      mu.comp (Subgroup.inclusion
                        ((compactCartanIntersection_eq θ Q).le.trans inf_le_right)) = δ ∧
                      (∀ l : (Subgroup.connectedComponentOfOne (pt ⟶ G.X)).comap
                          (cartanFixedSubgroup θ).subtype,
                        mu (l : cartanFixedSubgroup θ) = 1) ∧
                      ∀ (positiveRoots : Finset (Model A →ₗ[ℝ] ℝ))
                        (ν : Model A →ₗ[ℝ] ℂ),
                        HasSphericalDistinguishedPrincipalSeriesRestriction
                          (EG := EG) (EK := EK) Q (cartanFixedSubgroup θ) M
                          m logA δ mu positiveRoots ν := by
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
  obtain ⟨m, logA, hmc, hlogs, hmcomp, hret, b, k, hbs, hks, hbk, honK,
      hcompact, hrestrict⟩ :=
    exists_geometricBorel_principalSeries_identityComponent_equiv
      B T hB hBclosed hT hSplit hTB a ha f φ hf hfn hφ hE hF ϑ hϑ θ hreal hc hA hMmeet
        (EG := EG) (EB := EB) (EK := EK)
  obtain ⟨hfinite, hsquare⟩ :=
    compactCartanIntersection_finite_and_sq_eq_one G T hT hSplit θ Q hA
  let : Finite M := hfinite
  have hM : M = Q ⊓ K := compactCartanIntersection_eq θ Q
  have hMK : M ≤ K := hM.le.trans inf_le_right
  refine ⟨m, logA, hmc, hlogs, hmcomp, hret, b, k, hbs, hks, hbk, honK, hcompact, ?_⟩
  intro δ hδ
  obtain ⟨mu, hmuδ, hmu₀⟩ :=
    exists_compactRepresentation_of_trivial_on_ambientIdentityComponent
      K M hMK hMmeet δ hδ
  refine ⟨mu, hmuδ, hmu₀, ?_⟩
  intro positiveRoots ν
  have hfull := hasSphericalDistinguishedPrincipalSeriesRestriction_of_cartan_retraction
    Q K M hM hsquare hMmeet m logA hmc hlogs hret hmcomp b k
      (fun g ↦ (hbk g).1) hbs hks mu hmu₀ positiveRoots ν
  dsimp only at hfull
  rw [hmuδ] at hfull
  exact hfull

end Langlands.RealCoveringGroups
