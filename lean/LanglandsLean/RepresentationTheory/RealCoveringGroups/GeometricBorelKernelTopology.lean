import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelFiltration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCartanKernelTopology
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringInducingProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PrescribedSubgroupDifferential

/-!
# Original geometric Borel kernels and covering Cartan projections

The same original geometric Borel maps have a contractible finite-projection
kernel and retract onto the original compact Cartan. The original-subgroup
covering theorem therefore constructs a continuous finite Cartan retraction
on the actual inverse-image inducing subgroup under every covering.

`Multiplicative` writes the additive split logarithm as a group homomorphism.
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

local instance geometricBorelKernelPointTopologicalGroup (A : Grp (Over S))
    [IsAffine A.X.left] [Smooth A.X.hom] :
    IsTopologicalGroup (pt ⟶ A.X) := topologicalGroup_of_lieGroup (Chart A) ∞

local instance geometricBorelKernelAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

private theorem smooth_subgroup_subtype_and_mfderiv_range
    {EU HU U EG HG G EB HB : Type*}
    [NormedAddCommGroup EU] [NormedSpace ℝ EU] [FiniteDimensional ℝ EU]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [TopologicalSpace HU] [TopologicalSpace HG] [TopologicalSpace HB]
    {IU : ModelWithCorners ℝ EU HU} {IG : ModelWithCorners ℝ EG HG}
    (IB : ModelWithCorners ℝ EB HB)
    [Group U] [TopologicalSpace U] [T2Space U] [ChartedSpace HU U] [LieGroup IU ∞ U]
    [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    (i : U →* G) (hi : IsClosedEmbedding i) (hs : ContMDiff IU IG ∞ i)
    (B : Subgroup G) (hB : i.range = B)
    [ChartedSpace HB B] [LieGroup IB ∞ B] :
    ContMDiff IB IG ∞ B.subtype ∧
      (mfderiv IB IG B.subtype 1).toLinearMap.range =
        (mfderiv IU IG i 1).toLinearMap.range := by
  subst B
  exact smooth_range_subtype_and_mfderiv_range IB i hi hs

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
set_option maxHeartbeats 3000000 in
/-- The original geometric Borel factors have their original component and
positive-root differential identities, retract onto the original compact Cartan,
and have contractible finite-projection kernel. Every ambient covering has a
continuous lifted retraction on the actual inverse-image subgroups.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_geometricBorel_covering_inducing_factors
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    [HasCentralRadical ℝ (Tangent G)]
    (B T : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (hBclosed : IsClosedSubgroupScheme G B)
    [Smooth (B : Grp (Over S)).X.hom] [GeometricallyConnected (B : Grp (Over S)).X.hom]
    (hT : IsClosedSubgroupScheme G T) (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (hTB : T ≤ B) :
    let A := (T : Grp (Over S))
    let C := (B : Grp (Over S))
    let Q := subgroupSchemePoints G B pt
    let : IsClosedImmersion T.arrow.hom.hom.left := hT
    let : IsClosedImmersion B.arrow.hom.hom.left := hBclosed
    let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : IsAffine C.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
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
          (_hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
          [CompactSpace (cartanFixedSubgroup θ)],
          borelThetaIntersection θ Q = subgroupSchemePoints G T pt →
          ∀ {E HB : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
            [FiniteDimensional ℝ E] [TopologicalSpace HB] (IB : ModelWithCorners ℝ E HB)
            [ChartedSpace HB Q] [LieGroup IB ∞ Q],
            ∃ H : a, (∀ α : a.root, α.1 H ≠ 0) ∧
              ∃ (s : A ⟶ C) (p : C ⟶ A),
                s ≫ B.arrow = T.arrow ∧ s ≫ p = 𝟙 A ∧
                let i : (pt ⟶ C.X) →* (pt ⟶ G.X) :=
                  ((yonedaGrp.map B.arrow).app (op pt)).hom
                let j : (pt ⟶ A.X) →* (pt ⟶ G.X) :=
                  ((yonedaGrp.map T.arrow).app (op pt)).hom
                let pR : (pt ⟶ C.X) →* (pt ⟶ A.X) :=
                  ((yonedaGrp.map p).app (op pt)).hom
                let tangentCoordinates :=
                  LieGroups.lieAlgebraModelEquiv (I := Chart A) (G := pt ⟶ A.X)
                ∃ m : Q →* compactCartanIntersection θ Q,
                  ∃ logA : Q →* Multiplicative (Model A),
                    Continuous m ∧ ContMDiff IB 𝓘(ℝ, Model A) ∞ (fun b ↦ (logA b).toAdd) ∧
                    (∀ x : pt ⟶ C.X,
                      (m (i.rangeRestrict x) : pt ⟶ G.X) *
                        j (lieGroupExp (I := Chart A)
                          (tangentCoordinates.symm (logA (i.rangeRestrict x)).toAdd)) =
                            j (pR x)) ∧
                    (∀ b : Q, (b : pt ⟶ G.X) ∈
                      Subgroup.connectedComponentOfOne (pt ⟶ G.X) →
                        (m b : pt ⟶ G.X) ∈
                          Subgroup.connectedComponentOfOne (pt ⟶ G.X)) ∧
                    (∀ x : pt ⟶ C.X, i x ∈
                      Subgroup.connectedComponentOfOne (pt ⟶ G.X) ↔
                        j (pR x) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X)) ∧
                    ContMDiff IB (Chart G) ∞ Q.subtype ∧
                    (mfderiv IB (Chart G) Q.subtype 1).toLinearMap.range =
                      a.toSubmodule ⊔ (⨆ α : {α : a.root // 0 < α.1 H},
                        (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) ∧
                    (∀ x : compactCartanIntersection θ Q, m (Subgroup.inclusion
                      ((compactCartanIntersection_eq θ Q).le.trans inf_le_left) x) = x) ∧
                    ContractibleSpace m.ker ∧ SimplyConnectedSpace m.ker ∧
                    LocallyPathConnectedSpace m.ker ∧
                    ∀ {Ghat : Type*} [Group Ghat] [TopologicalSpace Ghat]
                      [IsTopologicalGroup Ghat] (q : Ghat →* (pt ⟶ G.X))
                      (_hq : IsCoveringMap (q : Ghat → (pt ⟶ G.X))),
                      ∃ mhat : Q.comap q →* (compactCartanIntersection θ Q).comap q,
                        Continuous mhat ∧
                        (∀ b, q.subgroupComap (compactCartanIntersection θ Q) (mhat b) =
                          m (q.subgroupComap Q b)) ∧
                        ∀ x : (compactCartanIntersection θ Q).comap q,
                          mhat (Subgroup.inclusion (Subgroup.comap_mono
                            ((compactCartanIntersection_eq θ Q).le.trans inf_le_left)) x) = x := by
  dsimp only
  let A := (T : Grp (Over S))
  let C := (B : Grp (Over S))
  let Q := subgroupSchemePoints G B pt
  let : IsClosedImmersion T.arrow.hom.hom.left := hT
  let : IsClosedImmersion B.arrow.hom.hom.left := hBclosed
  let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : IsAffine C.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
  let : Smooth A.X.hom := hSplit.smooth
  intro a _ _ ha f φ hf hfn hφ hE hF ϑ hϑ θ hreal _ hA E HB _ _ _ _ IB _ _
  obtain ⟨H, hreg, n, ρ, w, weights, c, s, p, hρ, _, _, hc, hpoints,
      hs, hsp, hr, hrange⟩ :=
    exists_geometricBorel_filtration_splitTorus_projection B T hB hBclosed hT hSplit hTB
      a ha f φ hf hfn hφ hE hF
  let : IsClosedImmersion ρ.hom.hom.left := hρ
  obtain ⟨m, logA, hmc, hlogs, hfactor, hmcomp, hret, htop⟩ :=
    exists_original_filtration_inducing_factors_with_kernel_topology
      G T B hT hSplit hBclosed ϑ hϑ θ hreal hA
      ρ weights hpoints (c ≫ T.arrow) hc s p hsp hs hr IB
  let i : (pt ⟶ C.X) →* (pt ⟶ G.X) := ((yonedaGrp.map B.arrow).app (op pt)).hom
  let j : (pt ⟶ A.X) →* (pt ⟶ G.X) := ((yonedaGrp.map T.arrow).app (op pt)).hom
  let pR : (pt ⟶ C.X) →* (pt ⟶ A.X) := ((yonedaGrp.map p).app (op pt)).hom
  have hrr : (p ≫ s) ≫ (p ≫ s) = p ≫ s := by
    rw [Category.assoc, ← Category.assoc s p s, hsp, Category.id_comp]
  have hcomp (x : pt ⟶ C.X) :
      i x ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X) ↔
        j (pR x) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X) := by
    have h := cocharacterFiltration_specialization_mem_identityComponent_iff
      ρ weights B hBclosed hpoints (c ≫ T.arrow) hc (p ≫ s) hrr hr x
    have hproj : j (pR x) = x ≫ ((p ≫ s) ≫ B.arrow).hom.hom := by
      rw [Category.assoc p s B.arrow, hs]
      change (x ≫ p.hom.hom) ≫ T.arrow.hom.hom = x ≫ (p ≫ T.arrow).hom.hom
      rw [Grp.comp_hom_hom, Category.assoc]
    rwa [← hproj] at h
  have htransfer : ContMDiff IB (Chart G) ∞ (subgroupSchemePoints G B pt).subtype ∧
      (mfderiv IB (Chart G) (subgroupSchemePoints G B pt).subtype 1).toLinearMap.range =
        (LieGroups.homLieDifferential (I := Chart (B : Grp (Over S))) (J := Chart G)
          (show (pt ⟶ (B : Grp (Over S)).X) →* (pt ⟶ G.X) from
            ((yonedaGrp.map B.arrow).app (op pt)).hom)).toLinearMap.range := by
    exact smooth_subgroup_subtype_and_mfderiv_range IB i
      (isClosedEmbedding_realPoints_closedImmersion B.arrow.hom.hom)
      (TauCeti.Lie.contMDiff_of_continuous_monoidHom _
        (continuous_realPoints_postcomp B.arrow.hom.hom)) Q rfl
  refine ⟨H, hreg, s, p, hs, hsp, m, logA, hmc, hlogs, hfactor, hmcomp, hcomp,
    htransfer.1, htransfer.2.trans hrange, hret, htop.1, htop.2.1, htop.2.2, ?_⟩
  intro Ghat _ _ _ q hq
  let : SimplyConnectedSpace m.ker := htop.2.1
  let : LocallyPathConnectedSpace m.ker := htop.2.2
  exact exists_preimage_inducing_cartan_projection q hq Q (compactCartanIntersection θ Q)
    ((compactCartanIntersection_eq θ Q).le.trans inf_le_left) m hmc hret

end Langlands.RealCoveringGroups
