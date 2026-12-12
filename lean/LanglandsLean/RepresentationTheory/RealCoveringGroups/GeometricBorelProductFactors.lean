import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelKernelProductFactors

/-!
# Smooth global factors for the original geometric Borel

The original geometric Borel projection supplies finite and positive
Cartan factors. The Cartan involution negates the torus differential image.
The Borel and compact inclusion differentials are therefore complementary,
and the original real group has smooth Borel and compact factors.

The multiplicative notation on the additive torus tangent coordinates
expresses an additive logarithm as a group homomorphism.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite Topology TauCeti
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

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

local instance geometricBorelProductPointTopologicalGroup (A : Grp (Over S)) [IsAffine A.X.left] [Smooth A.X.hom] :
    IsTopologicalGroup (pt ⟶ A.X) := topologicalGroup_of_lieGroup (Chart A) ∞

local instance geometricBorelProductAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The same original Borel inducing maps and global smooth factors may be
chosen with the finite map restricting to the identity on the original
compact Cartan. The torus section and projection prove this normalization
for these same witnesses.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_geometricBorel_smooth_product_factors_with_cartan_retraction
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
          ∀ {EB EK : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
            [FiniteDimensional ℝ EB] [NormedAddCommGroup EK] [NormedSpace ℝ EK]
            [FiniteDimensional ℝ EK]
            [ChartedSpace EB Q] [LieGroup 𝓘(ℝ, EB) ∞ Q]
            [ChartedSpace EK (cartanFixedSubgroup θ)]
            [LieGroup 𝓘(ℝ, EK) ∞ (cartanFixedSubgroup θ)],
            ∃ m : Q →* compactCartanIntersection θ Q,
              ∃ logA : Q →* Multiplicative (Model A),
              Continuous m ∧ ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, Model A) ∞
                (fun y ↦ (logA y).toAdd) ∧
              (∀ y : Q, (y : pt ⟶ G.X) ∈
                Subgroup.connectedComponentOfOne (pt ⟶ G.X) →
                  (m y : pt ⟶ G.X) ∈
                    Subgroup.connectedComponentOfOne (pt ⟶ G.X)) ∧
              (∀ x : compactCartanIntersection θ Q,
                m (Subgroup.inclusion
                  ((compactCartanIntersection_eq θ Q).le.trans inf_le_left) x) = x) ∧
              ∃ b : (pt ⟶ G.X) → Q,
                ∃ k : (pt ⟶ G.X) → cartanFixedSubgroup θ,
                  ContMDiff (Chart G) 𝓘(ℝ, EB) ∞ b ∧
                  ContMDiff (Chart G) 𝓘(ℝ, EK) ∞ k ∧
                  (∀ g, (b g : pt ⟶ G.X) * (k g : pt ⟶ G.X) = g ∧ m (b g) = 1 ∧
                    (b g : pt ⟶ G.X) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X) ∧
                    ((k g : pt ⟶ G.X) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X) ↔
                      g ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X))) ∧
                  ∀ x : cartanFixedSubgroup θ, b x = 1 ∧ k x = x := by
  dsimp only
  intro a _ _ ha f φ hf hfn hφ hE hF ϑ hϑ θ hreal hc hA EB EK _ _ _ _ _ _ _ _ _ _
  obtain ⟨_, _, _, _, _, _, m, logA, hm, hlog, _, hcomp, _, _, _, hret,
      _, _, _, factors⟩ :=
    exists_geometricBorel_smooth_product_factors_with_kernel_topology
      B T hB hBclosed hT hSplit hTB a ha f φ hf hfn hφ hE hF ϑ hϑ θ hreal hc hA
        (EB := EB) (EK := EK)
  exact ⟨m, logA, hm, hlog, hcomp, hret, factors⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The original geometric Borel and compact fixed subgroup admit smooth
global product factors under the original split Cartan and integrated
rank-one hypotheses, together with the finite Cartan projection and smooth
additive split logarithm on that Borel. The Borel factor has trivial finite Cartan factor
and lies in the ambient identity component. The compact factor lies in
the same ambient component as the original point.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_geometricBorel_smooth_product_factors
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
          ∀ {EB EK : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
            [FiniteDimensional ℝ EB] [NormedAddCommGroup EK] [NormedSpace ℝ EK]
            [FiniteDimensional ℝ EK]
            [ChartedSpace EB Q] [LieGroup 𝓘(ℝ, EB) ∞ Q]
            [ChartedSpace EK (cartanFixedSubgroup θ)]
            [LieGroup 𝓘(ℝ, EK) ∞ (cartanFixedSubgroup θ)],
            ∃ m : Q →* compactCartanIntersection θ Q,
              ∃ logA : Q →* Multiplicative (Model A),
              Continuous m ∧ ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, Model A) ∞
                (fun y ↦ (logA y).toAdd) ∧
              (∀ y : Q, (y : pt ⟶ G.X) ∈
                Subgroup.connectedComponentOfOne (pt ⟶ G.X) →
                  (m y : pt ⟶ G.X) ∈
                    Subgroup.connectedComponentOfOne (pt ⟶ G.X)) ∧
              ∃ b : (pt ⟶ G.X) → Q,
                ∃ k : (pt ⟶ G.X) → cartanFixedSubgroup θ,
                  ContMDiff (Chart G) 𝓘(ℝ, EB) ∞ b ∧
                  ContMDiff (Chart G) 𝓘(ℝ, EK) ∞ k ∧
                  (∀ g, (b g : pt ⟶ G.X) * (k g : pt ⟶ G.X) = g ∧ m (b g) = 1 ∧
                    (b g : pt ⟶ G.X) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X) ∧
                    ((k g : pt ⟶ G.X) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X) ↔
                      g ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X))) ∧
                  ∀ x : cartanFixedSubgroup θ, b x = 1 ∧ k x = x := by
  dsimp only
  let A := (T : Grp (Over S))
  let C := (B : Grp (Over S))
  let Q := subgroupSchemePoints G B pt
  let : IsClosedImmersion T.arrow.hom.hom.left := hT
  let : IsClosedImmersion B.arrow.hom.hom.left := hBclosed
  let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : IsAffine C.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
  let : Smooth A.X.hom := hSplit.smooth
  let : Smooth (G.X.left ↘ S) := inferInstanceAs (Smooth G.X.hom)
  let : GeometricallyConnected (G.X.left ↘ S) :=
    inferInstanceAs (GeometricallyConnected G.X.hom)
  intro a _ _ ha f φ hf hfn hφ hE hF ϑ hϑ θ hreal hc hA EB EK _ _ _ _ _ _ _ _ _ _
  obtain ⟨m, logA, hmc, hlogs, hmcomp, _, b, k, hbs, hks, hbk, honK⟩ :=
    exists_geometricBorel_smooth_product_factors_with_cartan_retraction
      B T hB hBclosed hT hSplit hTB a ha f φ hf hfn hφ hE hF ϑ hϑ θ hreal hc hA
        (EB := EB) (EK := EK)
  exact ⟨m, logA, hmc, hlogs, hmcomp, b, k, hbs, hks, hbk, honK⟩

end Langlands.RealCoveringGroups
