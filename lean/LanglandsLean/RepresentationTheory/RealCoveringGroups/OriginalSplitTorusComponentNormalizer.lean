import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanCentralizerGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComponentCartanNormalizer

/-! # Restriction of the original split torus normalizer -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] kernelOver kernelGrpObj kernelTopology kernelSmooth kernelCharts
  kernelLieGroup kernelT2 kernelMinSmoothness kernelFiniteDimensional

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)

variable {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2100000 in
/-- The original split torus is the centralizer of its real identity
component in the ambient real points.

Blueprint: unitary_shimura.compact_component_multiplicity
-/
theorem centralizer_componentIn_original_splitTorus
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over S))) :
    let T := (P : Grp (Over S))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    let j : (pt ⟶ T.X) →* (pt ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op pt)).hom
    ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a (Tangent G)],
      (LieGroups.homLieDifferential (I := Chart T) (J := Chart G) j).toLinearMap.range =
        a.toSubmodule →
      let A := subgroupSchemePoints G P pt
      Subgroup.centralizer (connectedComponentIn (A : Set (pt ⟶ G.X)) 1) = A := by
  intro T _ _ _ j a _ _ ha A
  let j₀ := P.arrow.hom.hom.left
  let : j₀.IsOver S := ⟨Over.w P.arrow.hom.hom⟩
  let : IsMonHom (j₀.asOver S) := inferInstanceAs (IsMonHom P.arrow.hom.hom)
  have hj : ContMDiff (Chart T) (Chart G) ∞ j := contMDiff_realPointsMap T.X.left j₀
  let : CompleteSpace (Model T) := FiniteDimensional.complete ℝ _
  have hsub : lieGroupExp (I := Chart G) '' (a : Set (Tangent G)) ⊆
      connectedComponentIn (A : Set (pt ⟶ G.X)) 1 := by
    rintro _ ⟨X, hX, rfl⟩
    have h := (ha.symm ▸ hX : X ∈
      (LieGroups.homLieDifferential (I := Chart T) (J := Chart G) j).toLinearMap.range)
    obtain ⟨Y, hY⟩ := h
    let c (s : ℝ) := j (lieGroupExp (I := Chart T) (s • Y))
    have hc : Continuous c := hj.continuous.comp (contMDiff_lieGroupExp_smul Y).continuous
    have hcA : Set.MapsTo c Set.univ (A : Set (pt ⟶ G.X)) := fun s _ ↦ ⟨_, rfl⟩
    have hc₀ : c 0 = 1 := by simp [c, lieGroupExp_zero]
    have hc₁ : c 1 = lieGroupExp (I := Chart G) X := by
      simp only [c, one_smul, lieGroupExp_naturality j hj]
      exact congrArg (lieGroupExp (I := Chart G)) hY
    have h1 : (1 : ℝ) ∈ connectedComponentIn (Set.univ : Set ℝ) 0 := by
      rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
      trivial
    have h' := hc.continuousOn.mapsTo_connectedComponentIn (Set.mem_univ (0 : ℝ)) h1
    rw [hc₁, hc₀] at h'
    exact connectedComponentIn_mono _ hcA.image_subset h'
  apply le_antisymm
  · exact (Subgroup.centralizer_le hsub).trans
      (centralizer_splitCartan_exponentials_eq_splitTorus P hP hT a ha).le
  · intro x hx
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := connectedComponentIn_subset _ _ hy
    change j u = x at hu
    change j v = y at hv
    rw [← hu, ← hv, ← map_mul, ← map_mul, realPoints_mul_comm T hT]

set_option backward.isDefEq.respectTransparency false in
/-- The normalizer of the original split torus restricted to the real
identity component is the restriction of the full original normalizer.

Blueprint: unitary_shimura.compact_component_multiplicity
-/
theorem original_splitTorus_normalizer_on_identityComponent
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over S))) :
    let T := (P : Grp (Over S))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    let j : (pt ⟶ T.X) →* (pt ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op pt)).hom
    ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a (Tangent G)],
      (LieGroups.homLieDifferential (I := Chart T) (J := Chart G) j).toLinearMap.range =
        a.toSubmodule →
      let : IsTopologicalGroup (pt ⟶ G.X) := topologicalGroup_of_lieGroup (Chart G) ∞
      let C := Subgroup.connectedComponentOfOne (pt ⟶ G.X)
      let A := subgroupSchemePoints G P pt
      Subgroup.normalizer (A.comap C.subtype : Set C) =
        (Subgroup.normalizer (A : Set (pt ⟶ G.X))).comap C.subtype := by
  intro T _ _ _ j a _ _ ha _ C A
  apply normalizer_comap_subtype_eq_of_component_centralizer
  · have h := connectedComponentIn_mono (1 : pt ⟶ G.X)
      (Set.subset_univ (A : Set (pt ⟶ G.X)))
    rw [connectedComponentIn_univ] at h
    exact h
  · exact centralizer_componentIn_original_splitTorus P hP hT a ha

end Langlands.RealCoveringGroups
