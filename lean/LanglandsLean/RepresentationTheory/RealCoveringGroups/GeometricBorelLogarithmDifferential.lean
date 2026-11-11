import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanLogarithmSection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelInducingFactors

/-!
# The actual logarithm differential for the original geometric Borel

The original closed split torus gives its own injective exponential and
actual inclusion differential. Its prescribed original Cartan range
constructs the coordinate map. The same original Borel factorization,
section and projection give the full-Cartan logarithm differential.

`Multiplicative V` denotes the original additive torus tangent coordinates.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti Topology
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] kernelOver kernelGrpObj kernelTopology kernelSmooth kernelCharts
  kernelLieGroup kernelT2 kernelMinSmoothness kernelFiniteDimensional

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

local instance geometricLogDifferentialRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual original torus differential constructs the original
full Cartan coordinate equivalence, with its precise differential formula.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_cartan_coordinates_of_torus_differential
    {ET HT T EG HG G V : Type*}
    [NormedAddCommGroup ET] [NormedSpace ℝ ET] [CompleteSpace ET]
    [TopologicalSpace HT] (IT : ModelWithCorners ℝ ET HT)
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    [Group T] [TopologicalSpace T] [ChartedSpace HT T] [LieGroup IT ∞ T]
    [BoundarylessManifold IT T] [T2Space T]
    [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    [BoundarylessManifold IG G] [T2Space G]
    [AddCommGroup V] [Module ℝ V]
    (j : T →* G) (hj : Function.Injective j) (hjs : ContMDiff IT IG ∞ j)
    (hexp : Function.Injective (lieGroupExp (I := IT) (G := T)))
    (c : GroupLieAlgebra IT T ≃ₗ[ℝ] V)
    (a : LieSubalgebra ℝ (GroupLieAlgebra IG G))
    (ha : (LieGroups.homLieDifferential (I := IT) (J := IG) j).toLinearMap.range =
      a.toSubmodule) :
    ∃ c₀ : a ≃ₗ[ℝ] V, ∀ X : GroupLieAlgebra IT T,
      (c₀.symm (c X) : GroupLieAlgebra IG G) =
        LieGroups.homLieDifferential (I := IT) (J := IG) j X := by
  let d := LieGroups.homLieHom j hjs
  have hd : Function.Injective d := by
    apply (injective_iff_map_eq_zero d).mpr
    intro X hX
    apply hexp
    apply hj
    have he := lieGroupExp_naturality (I := IT) (J := IG) j hjs X
    change j (lieGroupExp (I := IT) X) = lieGroupExp (I := IG) (d X) at he
    rw [hX, lieGroupExp_zero] at he
    simpa only [lieGroupExp_zero, map_one] using he
  let F : GroupLieAlgebra IT T →ₗ[ℝ] a :=
    { toFun := fun X ↦ ⟨d X, by
        change LieGroups.homLieDifferential (I := IT) (J := IG) j X ∈ a.toSubmodule
        rw [← ha]
        exact ⟨X, rfl⟩⟩
      map_add' := fun X Y ↦ Subtype.ext (d.map_add X Y)
      map_smul' := fun r X ↦ Subtype.ext (d.map_smul r X) }
  have hF : Function.Bijective F := by
    constructor
    · intro X Y hXY
      exact hd (congrArg Subtype.val hXY)
    · intro X
      obtain ⟨Y, hY⟩ : (X : GroupLieAlgebra IG G) ∈
          (LieGroups.homLieDifferential (I := IT) (J := IG) j).toLinearMap.range := by
        rw [ha]
        exact X.property
      exact ⟨Y, Subtype.ext hY⟩
  let e := LinearEquiv.ofBijective F hF
  let c₀ := e.symm.trans c
  refine ⟨c₀, ?_⟩
  intro X
  change (e (c.symm (c X)) : GroupLieAlgebra IG G) = d X
  rw [c.symm_apply_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- The same original geometric Borel inducing witnesses give the
actual full-Cartan logarithm differential in their own original torus
coordinates. The exponent-two and exponential-injectivity hypotheses
of the general section theorem are derived from the original torus.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_geometricBorel_full_cartan_logarithm_differential
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    (B T : Subobject G) (hB : IsClosedSubgroupScheme G B)
    (hT : IsClosedSubgroupScheme G T) (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    [Smooth (B : Grp (Over S)).X.hom] :
    let A := (T : Grp (Over S))
    let C := (B : Grp (Over S))
    let Q := subgroupSchemePoints G B pt
    let : IsClosedImmersion T.arrow.hom.hom.left := hT
    let : IsClosedImmersion B.arrow.hom.hom.left := hB
    let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : IsAffine C.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
    let : Smooth A.X.hom := hSplit.smooth
    let i : (pt ⟶ C.X) →* (pt ⟶ G.X) := ((yonedaGrp.map B.arrow).app (op pt)).hom
    let j : (pt ⟶ A.X) →* (pt ⟶ G.X) := ((yonedaGrp.map T.arrow).app (op pt)).hom
    let c := LieGroups.lieAlgebraModelEquiv (I := Chart A) (G := pt ⟶ A.X)
    ∀ (a : LieSubalgebra ℝ (Tangent G)),
      (LieGroups.homLieDifferential (I := Chart A) (J := Chart G) j).toLinearMap.range =
        a.toSubmodule →
    ∀ (θ : MulAut (pt ⟶ G.X)) [CompactSpace (cartanFixedSubgroup θ)],
      borelThetaIntersection θ Q = subgroupSchemePoints G T pt →
    ∀ (s : A ⟶ C) (p : C ⟶ A), s ≫ B.arrow = T.arrow → s ≫ p = 𝟙 A →
    ∀ {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
      [FiniteDimensional ℝ EB] [ChartedSpace EB Q] [LieGroup 𝓘(ℝ, EB) ∞ Q],
    ∀ (m : Q →* compactCartanIntersection θ Q) (logA : Q →* Multiplicative (Model A)),
      ContMDiff 𝓘(ℝ, EB) (Chart G) ∞ Q.subtype →
      ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, Model A) ∞ (fun b ↦ (logA b).toAdd) →
      (∀ x : pt ⟶ C.X, (m (i.rangeRestrict x) : pt ⟶ G.X) *
        j (lieGroupExp (I := Chart A) (c.symm (logA (i.rangeRestrict x)).toAdd)) =
          j (x ≫ p.hom.hom)) →
      ∃ c₀ : a ≃ₗ[ℝ] Model A,
        (∀ X : Tangent A, (c₀.symm (c X) : Tangent G) =
          LieGroups.homLieDifferential (I := Chart A) (J := Chart G) j X) ∧
        ∀ (Y : GroupLieAlgebra 𝓘(ℝ, EB) Q)
          (hY : LieGroups.homLieDifferential
            (I := 𝓘(ℝ, EB)) (J := Chart G) Q.subtype Y ∈ a),
          mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, Model A) (fun b ↦ (logA b).toAdd) 1 Y =
            c₀ ⟨LieGroups.homLieDifferential
              (I := 𝓘(ℝ, EB)) (J := Chart G) Q.subtype Y, hY⟩ := by
  dsimp only
  let A := (T : Grp (Over S))
  let C := (B : Grp (Over S))
  let Q := subgroupSchemePoints G B pt
  let : IsClosedImmersion T.arrow.hom.hom.left := hT
  let : IsClosedImmersion B.arrow.hom.hom.left := hB
  let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : IsAffine C.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
  let : Smooth A.X.hom := hSplit.smooth
  let : Smooth (A.X.left ↘ S) := inferInstanceAs (Smooth A.X.hom)
  let : CompleteSpace (Model A) := FiniteDimensional.complete ℝ (Model A)
  let : CompleteSpace (Model G) := FiniteDimensional.complete ℝ (Model G)
  let i : (pt ⟶ C.X) →* (pt ⟶ G.X) := ((yonedaGrp.map B.arrow).app (op pt)).hom
  let j : (pt ⟶ A.X) →* (pt ⟶ G.X) := ((yonedaGrp.map T.arrow).app (op pt)).hom
  let c := LieGroups.lieAlgebraModelEquiv (I := Chart A) (G := pt ⟶ A.X)
  intro a ha θ _ hA s p hs hsp EB _ _ _ _ _ m logA hBi hlogs hfactor
  let : CompleteSpace EB := FiniteDimensional.complete ℝ EB
  let : ChartedSpace EB
      ((show (pt ⟶ (B : Grp (Over S)).X) →* (pt ⟶ G.X) from
        ((yonedaGrp.map B.arrow).app (op pt)).hom).range) :=
    inferInstanceAs (ChartedSpace EB (subgroupSchemePoints G B pt))
  let : LieGroup 𝓘(ℝ, EB) ∞
      ((show (pt ⟶ (B : Grp (Over S)).X) →* (pt ⟶ G.X) from
        ((yonedaGrp.map B.arrow).app (op pt)).hom).range) :=
    inferInstanceAs (LieGroup 𝓘(ℝ, EB) ∞ (subgroupSchemePoints G B pt))
  have hj : IsClosedEmbedding j :=
    isClosedEmbedding_realPoints_closedImmersion T.arrow.hom.hom
  have hjs : ContMDiff (Chart A) (Chart G) ∞ j :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom _
      (continuous_realPoints_postcomp T.arrow.hom.hom)
  have hexp := injective_splitTorus_lieGroupExp A hSplit
  obtain ⟨c₀, hc₀⟩ := exists_original_cartan_coordinates_of_torus_differential
    (Chart A) (Chart G) j hj.injective hjs hexp c.toLinearEquiv a ha
  let sR : (pt ⟶ A.X) →* (pt ⟶ C.X) := ((yonedaGrp.map s).app (op pt)).hom
  let pR : (pt ⟶ C.X) →* (pt ⟶ A.X) := ((yonedaGrp.map p).app (op pt)).hom
  have hspR (t : pt ⟶ A.X) : pR (sR t) = t := by
    change (t ≫ s.hom.hom) ≫ p.hom.hom = t
    rw [Category.assoc, ← Grp.comp_hom_hom, hsp]
    change t ≫ 𝟙 A.X = t
    exact Category.comp_id t
  have hisR (t : pt ⟶ A.X) : i (sR t) = j t := by
    change (t ≫ s.hom.hom) ≫ B.arrow.hom.hom = t ≫ T.arrow.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, hs]
  obtain ⟨_, hsquare⟩ := compactCartanIntersection_finite_and_sq_eq_one G T hT hSplit θ Q hA
  refine ⟨c₀, hc₀, ?_⟩
  exact original_logarithm_mfderiv_on_full_cartan
    (T := pt ⟶ A.X) (C := pt ⟶ C.X) (G := pt ⟶ G.X)
    (Chart A) (Chart G) 𝓘(ℝ, EB)
    (show (pt ⟶ (B : Grp (Over S)).X) →* (pt ⟶ G.X) from
      ((yonedaGrp.map B.arrow).app (op pt)).hom)
    j sR pR hspR hisR hj.injective hjs hBi hexp c.toLinearEquiv
    a c₀ ha hc₀ (compactCartanIntersection θ Q) hsquare m logA hlogs hfactor

end Langlands.RealCoveringGroups
