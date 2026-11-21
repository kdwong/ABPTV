import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviLinearFactorComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSplitSeriesTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricTorusMapComplementarySeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviGeometricSphericalNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelFiniteComponents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsSmoothMatrixRepresentation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Comparison of specified spherical normalizations under the original torus map -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite Topology
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj Classical ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj
  originalCompactComponentsSmooth originalCompactComponentsTopology originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsRegularity originalCompactComponentsT2
  originalCompactComponentsFinite originalCompactComponentsAlgClosure
attribute [local instance] originalAlgebraicCoverTopologicalGroup
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

private theorem torus_range_of_cartan_coordinates
    {U V L : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [LieRing L] [LieAlgebra ℝ L] (a : LieSubalgebra ℝ L)
    (d : U →ₗ[ℝ] L) (t : U ≃ₗ[ℝ] V) (c : a ≃ₗ[ℝ] V)
    (hc : ∀ x, (c.symm (t x) : L) = d x) :
    d.range = a.toSubmodule := by
  let b := t.trans c.symm
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact (hc x) ▸ (b x).property
  · intro hy
    obtain ⟨x, hx⟩ := b.surjective ⟨y, hy⟩
    exact ⟨x, (hc x).symm.trans (congrArg Subtype.val hx)⟩

private theorem cartan_coordinates_eq_of_torus_differential
    {U V L : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [LieRing L] [LieAlgebra ℝ L] (a : LieSubalgebra ℝ L)
    (t : U ≃ₗ[ℝ] V) (c c' : a ≃ₗ[ℝ] V)
    (h : ∀ x, (c.symm (t x) : L) = (c'.symm (t x) : L)) : c = c' := by
  have he : c.symm = c'.symm := by
    apply LinearEquiv.ext
    intro v
    obtain ⟨x, rfl⟩ := t.surjective v
    exact Subtype.ext (h x)
  exact congrArg LinearEquiv.symm he

set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 260000 in
/-- The torus-map comparison of spherical constituents applies to
the two specified geometric Borel factorizations. The parameter
map is the inverse restriction of the prescribed Lie isomorphism
in the specified split-Cartan coordinates.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem original_geometric_sphericalComparison_of_specified_factorizations
    (G₁ G₂ : Grp (Over S))
    [IsAffine G₁.X.left] [Smooth G₁.X.hom] [GeometricallyConnected G₁.X.hom]
    [IsAffine G₂.X.left] [Smooth G₂.X.hom] [GeometricallyConnected G₂.X.hom]
    (T₁ B₁ : Subobject G₁) (T₂ B₂ : Subobject G₂)
    (hT₁ : IsGeometricMaximalTorus ℝ ℂ G₁ T₁)
    (hT₂ : IsGeometricMaximalTorus ℝ ℂ G₂ T₂)
    (hSplit₁ : IsSplitTorus ℝ (T₁ : Grp (Over S)))
    (hSplit₂ : IsSplitTorus ℝ (T₂ : Grp (Over S)))
    (hB₁ : IsGeometricBorelSubgroup ℝ ℂ G₁ B₁)
    (hB₂ : IsGeometricBorelSubgroup ℝ ℂ G₂ B₂)
    (hTB₁ : T₁ ≤ B₁) (hTB₂ : T₂ ≤ B₂)
    (ϑ₁ : G₁ ⟶ G₁) (ϑ₂ : G₂ ⟶ G₂)
    (hϑ₁ : ϑ₁ ≫ ϑ₁ = 𝟙 G₁) (hϑ₂ : ϑ₂ ≫ ϑ₂ = 𝟙 G₂)
    (θ₁ : MulAut (pt ⟶ G₁.X)) (θ₂ : MulAut (pt ⟶ G₂.X))
    (hreal₁ : ∀ x, θ₁ x = x ≫ ϑ₁.hom.hom)
    (hreal₂ : ∀ x, θ₂ x = x ≫ ϑ₂.hom.hom)
    (hc₁ : @IsCompact (points ℝ G₁.X.left ℂ) (complexPointsTopology G₁.X.left)
      {z | z ≫ ϑ₁.hom.hom = points.map ℝ G₁.X.left Complex.conjAe.toAlgHom z})
    (hc₂ : @IsCompact (points ℝ G₂.X.left ℂ) (complexPointsTopology G₂.X.left)
      {z | z ≫ ϑ₂.hom.hom = points.map ℝ G₂.X.left Complex.conjAe.toAlgHom z})
    (hA₁ : borelThetaIntersection θ₁ (subgroupSchemePoints G₁ B₁ pt) =
      subgroupSchemePoints G₁ T₁ pt)
    (hA₂ : borelThetaIntersection θ₂ (subgroupSchemePoints G₂ B₂ pt) =
      subgroupSchemePoints G₂ T₂ pt) :
    let A₁ := (T₁ : Grp (Over S))
    let A₂ := (T₂ : Grp (Over S))
    let C₁ := (B₁ : Grp (Over S))
    let C₂ := (B₂ : Grp (Over S))
    let : IsClosedImmersion T₁.arrow.hom.hom.left := hT₁.1
    let : IsClosedImmersion T₂.arrow.hom.hom.left := hT₂.1
    let : IsClosedImmersion B₁.arrow.hom.hom.left :=
      isClosedSubgroupScheme_of_geometricBorel G₁ B₁ hB₁
    let : IsClosedImmersion B₂.arrow.hom.hom.left :=
      isClosedSubgroupScheme_of_geometricBorel G₂ B₂ hB₂
    let : IsAffine A₁.X.left := isAffine_of_isAffineHom T₁.arrow.hom.hom.left
    let : IsAffine A₂.X.left := isAffine_of_isAffineHom T₂.arrow.hom.hom.left
    let : IsAffine C₁.X.left := isAffine_of_isAffineHom B₁.arrow.hom.hom.left
    let : IsAffine C₂.X.left := isAffine_of_isAffineHom B₂.arrow.hom.hom.left
    let : Smooth A₁.X.hom := hSplit₁.smooth
    let : Smooth A₂.X.hom := hSplit₂.smooth
    let : Smooth C₁.X.hom := (smooth_geometricallyConnected_of_geometricBorel G₁ B₁ hB₁).1
    let : Smooth C₂.X.hom := (smooth_geometricallyConnected_of_geometricBorel G₂ B₂ hB₂).1
    let Q₁ := subgroupSchemePoints G₁ B₁ pt
    let Q₂ := subgroupSchemePoints G₂ B₂ pt
    let K₁ := cartanFixedSubgroup θ₁
    letI monoidK₁ : Monoid K₁ := (Subgroup.toGroup K₁).toMonoid
    let K₂ := cartanFixedSubgroup θ₂
    letI monoidK₂ : Monoid K₂ := (Subgroup.toGroup K₂).toMonoid
    let M₁ := compactCartanIntersection θ₁ Q₁
    let M₂ := compactCartanIntersection θ₂ Q₂
    let i₁ : (pt ⟶ C₁.X) →* (pt ⟶ G₁.X) :=
      ((yonedaGrp.map B₁.arrow).app (op pt)).hom
    let i₂ : (pt ⟶ C₂.X) →* (pt ⟶ G₂.X) :=
      ((yonedaGrp.map B₂.arrow).app (op pt)).hom
    let j₁ : (pt ⟶ A₁.X) →* (pt ⟶ G₁.X) :=
      ((yonedaGrp.map T₁.arrow).app (op pt)).hom
    let j₂ : (pt ⟶ A₂.X) →* (pt ⟶ G₂.X) :=
      ((yonedaGrp.map T₂.arrow).app (op pt)).hom
    let cT₁ := LieGroups.lieAlgebraModelEquiv (I := Chart A₁) (G := pt ⟶ A₁.X)
    let cT₂ := LieGroups.lieAlgebraModelEquiv (I := Chart A₂) (G := pt ⟶ A₂.X)
    ∀ (a₁ : LieSubalgebra ℝ (Tangent G₁)) [a₁.IsCartanSubalgebra]
      (H₁ : a₁) (c₁ : a₁ ≃ₗ[ℝ] Model A₁)
      (s₁ : A₁ ⟶ C₁) (p₁ : C₁ ⟶ A₁)
      (m₁ : Q₁ →* M₁) (log₁ : Q₁ →* Multiplicative (Model A₁)),
      (LieGroups.homLieDifferential (I := Chart C₁) (J := Chart G₁) i₁).toLinearMap.range =
        a₁.toSubmodule ⊔ (⨆ α : {α : a₁.root // 0 < α.1 H₁},
          (rootSpace a₁ (α.1.1 : a₁ → ℝ)).toSubmodule) →
      (∀ X : Tangent A₁, (c₁.symm (cT₁ X) : Tangent G₁) =
        LieGroups.homLieDifferential (I := Chart A₁) (J := Chart G₁) j₁ X) →
      s₁ ≫ B₁.arrow = T₁.arrow → s₁ ≫ p₁ = 𝟙 A₁ →
      (∀ x : pt ⟶ C₁.X, (m₁ (i₁.rangeRestrict x) : pt ⟶ G₁.X) *
        j₁ (lieGroupExp (I := Chart A₁) (cT₁.symm (log₁ (i₁.rangeRestrict x)).toAdd)) =
          j₁ (x ≫ p₁.hom.hom)) →
    ∀ (a₂ : LieSubalgebra ℝ (Tangent G₂)) [a₂.IsCartanSubalgebra]
      (H₂ : a₂) (c₂ : a₂ ≃ₗ[ℝ] Model A₂)
      (s₂ : A₂ ⟶ C₂) (p₂ : C₂ ⟶ A₂)
      (m₂ : Q₂ →* M₂) (log₂ : Q₂ →* Multiplicative (Model A₂)),
      (LieGroups.homLieDifferential (I := Chart C₂) (J := Chart G₂) i₂).toLinearMap.range =
        a₂.toSubmodule ⊔ (⨆ α : {α : a₂.root // 0 < α.1 H₂},
          (rootSpace a₂ (α.1.1 : a₂ → ℝ)).toSubmodule) →
      (∀ X : Tangent A₂, (c₂.symm (cT₂ X) : Tangent G₂) =
        LieGroups.homLieDifferential (I := Chart A₂) (J := Chart G₂) j₂ X) →
      s₂ ≫ B₂.arrow = T₂.arrow → s₂ ≫ p₂ = 𝟙 A₂ →
      (∀ x : pt ⟶ C₂.X, (m₂ (i₂.rangeRestrict x) : pt ⟶ G₂.X) *
        j₂ (lieGroupExp (I := Chart A₂) (cT₂.symm (log₂ (i₂.rangeRestrict x)).toAdd)) =
          j₂ (x ≫ p₂.hom.hom)) →
    ∀ (e : Tangent G₁ ≃ₗ⁅ℝ⁆ Tangent G₂) (hmap : a₁.map e.toLieHom = a₂),
    let F := c₂.symm.trans ((e.ofSubalgebras a₁ a₂ hmap).symm.toLinearEquiv.trans c₁)
    let roots₁ := (Finset.univ.filter (fun α : a₁.root ↦ 0 < α.1 H₁)).image
      (fun α ↦ (α.1 : a₁ →ₗ[ℝ] ℝ).comp c₁.symm.toLinearMap)
    let P₁ := fun ν : Model A₁ →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries (Chart G₁)
      Q₁ K₁ m₁ log₁ (Representation.trivial ℂ M₁ ℂ) roots₁ ν
    let : ∀ ν, AddCommGroup (P₁ ν).toSubmodule :=
      fun ν ↦ Submodule.addCommGroup (P₁ ν).toSubmodule
    let U₁ := distinguishedComplementarySeries (A := Model A₁) (L := Tangent G₁)
      (W := fun ν : Model A₁ →ₗ[ℝ] ℂ ↦ (P₁ ν).toSubmodule) (Representation.trivial ℂ K₁ ℂ)
      (fun ν ↦ (P₁ ν).toRepresentation)
      (fun ν ↦ normalizedPrincipalSeriesLieAction (Chart G₁) Q₁ K₁ m₁ log₁
        (Representation.trivial ℂ M₁ ℂ) roots₁ ν)
    let roots₂ := (Finset.univ.filter (fun α : a₂.root ↦ 0 < α.1 H₂)).image
      (fun α ↦ (α.1 : a₂ →ₗ[ℝ] ℝ).comp c₂.symm.toLinearMap)
    let P₂ := fun ν : Model A₂ →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries (Chart G₂)
      Q₂ K₂ m₂ log₂ (Representation.trivial ℂ M₂ ℂ) roots₂ ν
    let : ∀ ν, AddCommGroup (P₂ ν).toSubmodule :=
      fun ν ↦ Submodule.addCommGroup (P₂ ν).toSubmodule
    let U₂ := distinguishedComplementarySeries (A := Model A₂) (L := Tangent G₂)
      (W := fun ν : Model A₂ →ₗ[ℝ] ℂ ↦ (P₂ ν).toSubmodule) (Representation.trivial ℂ K₂ ℂ)
      (fun ν ↦ (P₂ ν).toRepresentation)
      (fun ν ↦ normalizedPrincipalSeriesLieAction (Chart G₂) Q₂ K₂ m₂ log₂
        (Representation.trivial ℂ M₂ ℂ) roots₂ ν)
    U₁ = (fun ν : Model A₁ →ₗ[ℝ] ℂ ↦ ν.comp F.toLinearMap) ⁻¹' U₂ ∧
    ∀ {N₁ N₂ : Type} [Group N₁] [Group N₂]
      (m₁' : Q₁ →* N₁) (m₂' : Q₂ →* N₂) (ν : Model A₁ →ₗ[ℝ] ℂ),
      (SphericalPrincipalSeriesUnitarizable (F := Model G₁) Q₁ K₁ m₁' log₁ roots₁ ν ↔
        SphericalPrincipalSeriesUnitarizable (F := Model G₂) Q₂ K₂ m₂' log₂ roots₂
          (ν.comp F.toLinearMap)) := by
  intro A₁ A₂ C₁ C₂ _ _ _ _ _ _ _ _ _ _ _ _ Q₁ Q₂ K₁ K₂ M₁ M₂ i₁ i₂ j₁ j₂ cT₁ cT₂
    a₁ _ H₁ c₁ s₁ p₁ m₁ log₁ hBimage₁ hcoord₁ hsB₁ hsp₁ hfactor₁
    a₂ _ H₂ c₂ s₂ p₂ m₂ log₂ hBimage₂ hcoord₂ hsB₂ hsp₂ hfactor₂
    e hmap F roots₁ P₁ add₁ U₁ roots₂ P₂ add₂ U₂
  let := add₁
  let := add₂
  obtain ⟨a₁', ha₁', a₂', ha₂', H₁', H₂', c₁', c₂', m₁', m₂', log₁', log₂',
    s₁', p₁', s₂', p₂', _, _, hBimage₁', hBimage₂', hsB₁', hsp₁', hsB₂', hsp₂',
    hfactor₁', hfactor₂', hcoord₁', hcoord₂', hcomparison⟩ :=
    exists_original_geometric_complementarySeries_prescribed_torus_maps
      G₁ G₂ T₁ B₁ T₂ B₂ hT₁ hT₂ hSplit₁ hSplit₂ hB₁ hB₂ hTB₁ hTB₂
      ϑ₁ ϑ₂ hϑ₁ hϑ₂ θ₁ θ₂ hreal₁ hreal₂ hc₁ hc₂ hA₁ hA₂
  let d₁ := LieGroups.homLieDifferential (I := Chart A₁) (J := Chart G₁) j₁
  have hTimage₁ : d₁.toLinearMap.range = a₁.toSubmodule :=
    torus_range_of_cartan_coordinates a₁ d₁.toLinearMap cT₁.toLinearEquiv c₁ hcoord₁
  have hTimage₁' : d₁.toLinearMap.range = a₁'.toSubmodule :=
    torus_range_of_cartan_coordinates a₁' d₁.toLinearMap cT₁.toLinearEquiv c₁' hcoord₁'
  have ha₁ : a₁' = a₁ := LieSubalgebra.toSubmodule_injective
    (hTimage₁'.symm.trans hTimage₁)
  subst a₁'
  have he₁ : c₁' = c₁ := cartan_coordinates_eq_of_torus_differential a₁ cT₁.toLinearEquiv _ _
    (fun X ↦ (hcoord₁' X).trans (hcoord₁ X).symm)
  subst c₁'
  let d₂ := LieGroups.homLieDifferential (I := Chart A₂) (J := Chart G₂) j₂
  have hTimage₂ : d₂.toLinearMap.range = a₂.toSubmodule :=
    torus_range_of_cartan_coordinates a₂ d₂.toLinearMap cT₂.toLinearEquiv c₂ hcoord₂
  have hTimage₂' : d₂.toLinearMap.range = a₂'.toSubmodule :=
    torus_range_of_cartan_coordinates a₂' d₂.toLinearMap cT₂.toLinearEquiv c₂' hcoord₂'
  have ha₂ : a₂' = a₂ := LieSubalgebra.toSubmodule_injective
    (hTimage₂'.symm.trans hTimage₂)
  subst a₂'
  have he₂ : c₂' = c₂ := cartan_coordinates_eq_of_torus_differential a₂ cT₂.toLinearEquiv _ _
    (fun X ↦ (hcoord₂' X).trans (hcoord₂ X).symm)
  subst c₂'
  have hTmap : d₁.toLinearMap.range.map e.toLinearEquiv.toLinearMap = d₂.toLinearMap.range := by
    rw [hTimage₁, hTimage₂]
    exact congrArg LieSubalgebra.toSubmodule hmap
  obtain ⟨_, hcomp, _⟩ := hcomparison e hTmap
  obtain ⟨nB₁, cB₁, hLB₁, hK₁, hQ₁⟩ := exists_geometricBorel_lieGroup_and_finite_components
    G₁ T₁ B₁ hT₁ hSplit₁ hB₁ hTB₁ ϑ₁ hϑ₁ θ₁ hreal₁ hc₁ hA₁
  obtain ⟨nB₂, cB₂, hLB₂, hK₂, hQ₂⟩ := exists_geometricBorel_lieGroup_and_finite_components
    G₂ T₂ B₂ hT₂ hSplit₂ hB₂ hTB₂ ϑ₂ hϑ₂ θ₂ hreal₂ hc₂ hA₂
  let := cB₁
  let := cB₂
  let := hLB₁
  let := hLB₂
  let := hK₁
  let := hK₂
  let := hQ₁
  let := hQ₂
  obtain ⟨n₁, ρ₁, hρ₁i, hρ₁⟩ := exists_faithful_smooth_realMatrixRepresentation G₁
  obtain ⟨n₂, ρ₂, hρ₂i, hρ₂⟩ := exists_faithful_smooth_realMatrixRepresentation G₂
  let : CompleteSpace (Matrix (Fin n₁) (Fin n₁) ℝ) := FiniteDimensional.complete ℝ _
  let : CompleteSpace (Matrix (Fin n₂) (Fin n₂) ℝ) := FiniteDimensional.complete ℝ _
  have hnorm₁ := geometricBorel_sphericalComplementarySeries_eq_of_factorizations
    B₁ T₁ (isClosedSubgroupScheme_of_geometricBorel G₁ B₁ hB₁) hT₁.1 hSplit₁
    ρ₁ hρ₁ hρ₁i θ₁ hA₁ (EB := Fin nB₁ → ℝ) a₁ ![H₁, H₁'] ![c₁, c₁]
    ![s₁, s₁'] ![p₁, p₁'] ![m₁, m₁'] ![log₁, log₁'] hTimage₁
    (by intro k; fin_cases k <;> first | exact hBimage₁ | exact hBimage₁')
    (by intro k; fin_cases k <;> exact hcoord₁)
    (by intro k; fin_cases k <;> first | exact hsB₁ | exact hsB₁')
    (by intro k; fin_cases k <;> first | exact hsp₁ | exact hsp₁')
    (by intro k; fin_cases k <;> first | exact hfactor₁ | exact hfactor₁')
  have hnorm₂ := geometricBorel_sphericalComplementarySeries_eq_of_factorizations
    B₂ T₂ (isClosedSubgroupScheme_of_geometricBorel G₂ B₂ hB₂) hT₂.1 hSplit₂
    ρ₂ hρ₂ hρ₂i θ₂ hA₂ (EB := Fin nB₂ → ℝ) a₂ ![H₂, H₂'] ![c₂, c₂]
    ![s₂, s₂'] ![p₂, p₂'] ![m₂, m₂'] ![log₂, log₂'] hTimage₂
    (by intro k; fin_cases k <;> first | exact hBimage₂ | exact hBimage₂')
    (by intro k; fin_cases k <;> exact hcoord₂)
    (by intro k; fin_cases k <;> first | exact hsB₂ | exact hsB₂')
    (by intro k; fin_cases k <;> first | exact hsp₂ | exact hsp₂')
    (by intro k; fin_cases k <;> first | exact hfactor₂ | exact hfactor₂')
  have hcomp' : U₁ = (fun ν : Model A₁ →ₗ[ℝ] ℂ ↦ ν.comp F.toLinearMap) ⁻¹' U₂ :=
    hnorm₁.trans (hcomp.trans
      (congrArg (fun U : Set (Model A₂ →ₗ[ℝ] ℂ) ↦
        (fun ν : Model A₁ →ₗ[ℝ] ℂ ↦ ν.comp F.toLinearMap) ⁻¹' U) hnorm₂.symm))
  constructor
  · exact hcomp'
  · intro N₁ N₂ _ _ m₁' m₂' ν
    have htest :
        SphericalPrincipalSeriesUnitarizable (F := Model G₁) Q₁ K₁ m₁ log₁ roots₁ ν ↔
          SphericalPrincipalSeriesUnitarizable (F := Model G₂) Q₂ K₂ m₂ log₂ roots₂
            (ν.comp F.toLinearMap) := by
      have hmem := Set.ext_iff.mp hcomp' ν
      dsimp only [Set.preimage, U₁, U₂, distinguishedComplementarySeries,
        Membership.mem, Set.instMembership, Set.Mem, Set.ofPred, P₁, P₂] at hmem
      exact hmem
    have h₁ := sphericalPrincipalSeriesUnitarizable_iff_of_retraction (F := Model G₁)
      Q₁ K₁ m₁' m₁ log₁ roots₁ ν
    have h₂ := sphericalPrincipalSeriesUnitarizable_iff_of_retraction (F := Model G₂)
      Q₂ K₂ m₂ m₂' log₂ roots₂ (ν.comp F.toLinearMap)
    constructor
    · intro h
      exact h₂.mp (htest.mp (h₁.mp h))
    · intro h
      exact h₁.mpr (htest.mpr (h₂.mpr h))

local instance geometricComparisonTangentFiniteDimensional {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group G] [TopologicalSpace G] [ChartedSpace F G] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, F) G) :=
  inferInstanceAs (FiniteDimensional ℝ F)

/-- The specified Cartan coordinates and inducing maps are those of a
geometric Borel factorization. The projection of a Borel point to the
split torus is the finite Cartan value times the exponential of the
logarithm.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
structure IsOriginalGeometricBorelFactorization
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    (T B : Subobject G) [IsAffine (T : Grp (Over S)).X.left] [Smooth (T : Grp (Over S)).X.hom]
    (θ : MulAut (pt ⟶ G.X))
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    (Y : a) (c : a ≃ₗ[ℝ] Model (T : Grp (Over S)))
    (m : subgroupSchemePoints G B pt →*
      ↥(subgroupSchemePoints G B pt ⊓ cartanFixedSubgroup θ))
    (logA : subgroupSchemePoints G B pt →* Multiplicative (Model (T : Grp (Over S)))) : Prop where
  maximalTorus : IsGeometricMaximalTorus ℝ ℂ G T
  splitTorus : IsSplitTorus ℝ (T : Grp (Over S))
  borel : IsGeometricBorelSubgroup ℝ ℂ G B
  torus_le_borel : T ≤ B
  cartanIntersection : borelThetaIntersection θ (subgroupSchemePoints G B pt) = subgroupSchemePoints G T pt
  involution : ∃ τ : G ⟶ G, τ ≫ τ = 𝟙 G ∧
    (∀ x, θ x = x ≫ τ.hom.hom) ∧
    @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ τ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z}
  torusProjection :
    let A := (T : Grp (Over S))
    let Q := (B : Grp (Over S))
    let : IsClosedImmersion T.arrow.hom.hom.left := maximalTorus.1
    let : IsClosedImmersion B.arrow.hom.hom.left := isClosedSubgroupScheme_of_geometricBorel G B borel
    let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : IsAffine Q.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
    let : Smooth A.X.hom := splitTorus.smooth
    let : Smooth Q.X.hom := (smooth_geometricallyConnected_of_geometricBorel G B borel).1
    let i : (pt ⟶ Q.X) →* (pt ⟶ G.X) := ((yonedaGrp.map B.arrow).app (op pt)).hom
    let j : (pt ⟶ A.X) →* (pt ⟶ G.X) := ((yonedaGrp.map T.arrow).app (op pt)).hom
    let cT := LieGroups.lieAlgebraModelEquiv (I := Chart A) (G := pt ⟶ A.X)
    ∃ (s : A ⟶ Q) (p : Q ⟶ A),
      (LieGroups.homLieDifferential (I := Chart Q) (J := Chart G) i).toLinearMap.range =
        a.toSubmodule ⊔ (⨆ α : {α : a.root // 0 < α.val Y},
          (rootSpace a (α.val.val : a → ℝ)).toSubmodule) ∧
      (∀ X : Tangent A, (c.symm (cT X) : Tangent G) =
        LieGroups.homLieDifferential (I := Chart A) (J := Chart G) j X) ∧
      s ≫ B.arrow = T.arrow ∧ s ≫ p = 𝟙 A ∧
      ∀ x : pt ⟶ Q.X, (m (i.rangeRestrict x) : pt ⟶ G.X) *
        j (lieGroupExp (I := Chart A) (cT.symm (logA (i.rangeRestrict x)).toAdd)) =
          j (x ≫ p.hom.hom)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- The geometric torus projection supplies the original Borel
factorization, with its finite Cartan retraction expressed on the
intersection of the Borel and compact subgroups.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_original_geometricBorelFactorization
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    (T B : Subobject G) (hT : IsGeometricMaximalTorus ℝ ℂ G T)
    (hSplit : IsSplitTorus ℝ (T : Grp (Over S))) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (hTB : T ≤ B) (τ : G ⟶ G) (hτ : τ ≫ τ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ τ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ τ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hA : borelThetaIntersection θ (subgroupSchemePoints G B pt) = subgroupSchemePoints G T pt) :
    let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
    let : IsAffine (T : Grp (Over S)).X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : Smooth (T : Grp (Over S)).X.hom := hSplit.smooth
    let Q := subgroupSchemePoints G B pt
    let K := cartanFixedSubgroup θ
    ∃ (a : LieSubalgebra ℝ (Tangent G)) (ha : a.IsCartanSubalgebra), letI := ha
    ∃ (Y : a) (c : a ≃ₗ[ℝ] Model (T : Grp (Over S)))
      (m : Q →* ↥(Q ⊓ K)) (logA : Q →* Multiplicative (Model (T : Grp (Over S)))),
      (∀ α : a.root, α.val Y ≠ 0) ∧ IsOriginalGeometricBorelFactorization G T B θ a Y c m logA := by
  intro iT aT sT Q K
  let := iT
  let := aT
  let := sT
  obtain ⟨a, ha, _, _, Y, _, c, _, m, _, logA, _, s, p, _, _, hY, _, hBimage, _,
    hsB, hsp, _, _, hfactor, _, hcoord, _, _⟩ :=
      exists_original_geometric_complementarySeries_prescribed_torus_maps
        G G T B T B hT hT hSplit hSplit hB hB hTB hTB
        τ τ hτ hτ θ θ hreal hreal hc hc hA hA
  let := ha
  let m' := (MulEquiv.subgroupCongr (compactCartanIntersection_eq θ Q)).toMonoidHom.comp m
  exact ⟨a, ha, Y, c, m', logA, hY, hT, hSplit, hB, hTB, hA,
    ⟨τ, hτ, hreal, hc⟩, ⟨s, p, hBimage, hcoord, hsB, hsp, hfactor⟩⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- Apply the spherical comparison to the given geometric Borel
factorizations, with the same Cartan retractions used for the Levi
constituents.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem original_geometric_sphericalComparison_of_borelFactorizations
    (G₁ G₂ : Grp (Over S))
    [IsAffine G₁.X.left] [Smooth G₁.X.hom] [GeometricallyConnected G₁.X.hom]
    [IsAffine G₂.X.left] [Smooth G₂.X.hom] [GeometricallyConnected G₂.X.hom]
    (T₁ B₁ : Subobject G₁) (T₂ B₂ : Subobject G₂)
    [IsAffine (T₁ : Grp (Over S)).X.left] [IsAffine (T₂ : Grp (Over S)).X.left]
    [Smooth (T₁ : Grp (Over S)).X.hom] [Smooth (T₂ : Grp (Over S)).X.hom]
    (θ₁ : MulAut (pt ⟶ G₁.X)) (θ₂ : MulAut (pt ⟶ G₂.X))
    (a₁ : LieSubalgebra ℝ (Tangent G₁)) [a₁.IsCartanSubalgebra]
    (a₂ : LieSubalgebra ℝ (Tangent G₂)) [a₂.IsCartanSubalgebra]
    (Y₁ : a₁) (Y₂ : a₂)
    (c₁ : a₁ ≃ₗ[ℝ] Model (T₁ : Grp (Over S))) (c₂ : a₂ ≃ₗ[ℝ] Model (T₂ : Grp (Over S)))
    (m₁ : subgroupSchemePoints G₁ B₁ pt →*
      ↥(subgroupSchemePoints G₁ B₁ pt ⊓ cartanFixedSubgroup θ₁))
    (m₂ : subgroupSchemePoints G₂ B₂ pt →*
      ↥(subgroupSchemePoints G₂ B₂ pt ⊓ cartanFixedSubgroup θ₂))
    (log₁ : subgroupSchemePoints G₁ B₁ pt →* Multiplicative (Model (T₁ : Grp (Over S))))
    (log₂ : subgroupSchemePoints G₂ B₂ pt →* Multiplicative (Model (T₂ : Grp (Over S))))
    (h₁ : IsOriginalGeometricBorelFactorization G₁ T₁ B₁ θ₁ a₁ Y₁ c₁ m₁ log₁)
    (h₂ : IsOriginalGeometricBorelFactorization G₂ T₂ B₂ θ₂ a₂ Y₂ c₂ m₂ log₂)
    (e : Tangent G₁ ≃ₗ⁅ℝ⁆ Tangent G₂) (hmap : a₁.map e.toLieHom = a₂) :
    let A₁ := (T₁ : Grp (Over S))
    let A₂ := (T₂ : Grp (Over S))
    let Q₁ := subgroupSchemePoints G₁ B₁ pt
    let Q₂ := subgroupSchemePoints G₂ B₂ pt
    let K₁ := cartanFixedSubgroup θ₁
    let K₂ := cartanFixedSubgroup θ₂
    let F := c₂.symm.trans ((e.ofSubalgebras a₁ a₂ hmap).symm.toLinearEquiv.trans c₁)
    let roots₁ := (Finset.univ.filter (fun α : a₁.root ↦ 0 < α.val Y₁)).image
      (fun α ↦ (α.val : a₁ →ₗ[ℝ] ℝ).comp c₁.symm.toLinearMap)
    let roots₂ := (Finset.univ.filter (fun α : a₂.root ↦ 0 < α.val Y₂)).image
      (fun α ↦ (α.val : a₂ →ₗ[ℝ] ℝ).comp c₂.symm.toLinearMap)
    ∀ ν : Model A₁ →ₗ[ℝ] ℂ,
      SphericalPrincipalSeriesUnitarizable (F := Model G₁) Q₁ K₁ m₁ log₁ roots₁ ν ↔
        SphericalPrincipalSeriesUnitarizable (F := Model G₂) Q₂ K₂ m₂ log₂ roots₂
          (ν.comp F.toLinearMap) := by
  intro A₁ A₂ Q₁ Q₂ K₁ K₂ F roots₁ roots₂ ν
  obtain ⟨τ₁, hτ₁, hreal₁, hc₁⟩ := h₁.involution
  obtain ⟨τ₂, hτ₂, hreal₂, hc₂⟩ := h₂.involution
  obtain ⟨s₁, p₁, hBimage₁, hcoord₁, hsB₁, hsp₁, hfactor₁⟩ := h₁.torusProjection
  obtain ⟨s₂, p₂, hBimage₂, hcoord₂, hsB₂, hsp₂, hfactor₂⟩ := h₂.torusProjection
  let r₁ := (MulEquiv.subgroupCongr (compactCartanIntersection_eq θ₁ Q₁).symm).toMonoidHom.comp m₁
  let r₂ := (MulEquiv.subgroupCongr (compactCartanIntersection_eq θ₂ Q₂).symm).toMonoidHom.comp m₂
  exact (original_geometric_sphericalComparison_of_specified_factorizations
    G₁ G₂ T₁ B₁ T₂ B₂ h₁.maximalTorus h₂.maximalTorus h₁.splitTorus h₂.splitTorus
    h₁.borel h₂.borel h₁.torus_le_borel h₂.torus_le_borel
    τ₁ τ₂ hτ₁ hτ₂ θ₁ θ₂ hreal₁ hreal₂ hc₁ hc₂ h₁.cartanIntersection h₂.cartanIntersection
    a₁ Y₁ c₁ s₁ p₁ r₁ log₁ hBimage₁ hcoord₁ hsB₁ hsp₁ hfactor₁
    a₂ Y₂ c₂ s₂ p₂ r₂ log₂ hBimage₂ hcoord₂ hsB₂ hsp₂ hfactor₂ e hmap).2 m₁ m₂ ν

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
set_option cleanup.letToHave false in
/-- The specified geometric spherical comparison of the reference
linear group and the original associated simple Levi factor uses the
Cartan square of their scaled coroots.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem original_geometric_LeviFactor_spherical_and_cartan_square
    (G₁ G₂ : Grp (Over S))
    [IsAffine G₁.X.left] [Smooth G₁.X.hom] [GeometricallyConnected G₁.X.hom]
    [IsAffine G₂.X.left] [Smooth G₂.X.hom] [GeometricallyConnected G₂.X.hom]
    (T₁ B₁ : Subobject G₁) (T₂ B₂ : Subobject G₂)
    [IsAffine (T₁ : Grp (Over S)).X.left] [IsAffine (T₂ : Grp (Over S)).X.left]
    [Smooth (T₁ : Grp (Over S)).X.hom] [Smooth (T₂ : Grp (Over S)).X.hom]
    (θ₁ : MulAut (pt ⟶ G₁.X)) (θ₂ : MulAut (pt ⟶ G₂.X))
    (a₁ : LieSubalgebra ℝ (Tangent G₁)) [a₁.IsCartanSubalgebra]
    [IsTriangularizable ℝ a₁ (Tangent G₁)]
    (a₂ : LieSubalgebra ℝ (Tangent G₂)) [a₂.IsCartanSubalgebra]
    [IsTriangularizable ℝ a₂ (Tangent G₂)]
    (Y₁ : a₁) (Y₂ : a₂)
    (c₁ : a₁ ≃ₗ[ℝ] Model (T₁ : Grp (Over S))) (c₂ : a₂ ≃ₗ[ℝ] Model (T₂ : Grp (Over S)))
    (m₁ : subgroupSchemePoints G₁ B₁ pt →*
      ↥(subgroupSchemePoints G₁ B₁ pt ⊓ cartanFixedSubgroup θ₁))
    (m₂ : subgroupSchemePoints G₂ B₂ pt →*
      ↥(subgroupSchemePoints G₂ B₂ pt ⊓ cartanFixedSubgroup θ₂))
    (log₁ : subgroupSchemePoints G₁ B₁ pt →* Multiplicative (Model (T₁ : Grp (Over S))))
    (log₂ : subgroupSchemePoints G₂ B₂ pt →* Multiplicative (Model (T₂ : Grp (Over S))))
    (hGeom₁ : IsOriginalGeometricBorelFactorization G₁ T₁ B₁ θ₁ a₁ Y₁ c₁ m₁ log₁)
    (hGeom₂ : IsOriginalGeometricBorelFactorization G₂ T₂ B₂ θ₂ a₂ Y₂ c₂ m₂ log₂):
    let A₁ := (T₁ : Grp (Over S))
    let A₂ := (T₂ : Grp (Over S))
    let Q₁ := subgroupSchemePoints G₁ B₁ pt
    let Q₂ := subgroupSchemePoints G₂ B₂ pt
    let K₁ := cartanFixedSubgroup θ₁
    let K₂ := cartanFixedSubgroup θ₂
    ∀ [IsKilling ℝ (Tangent G₁)] [LieAlgebra.IsSimple ℝ (Tangent G₁)]
      [IsKilling ℝ (Tangent G₂)] [LieAlgebra.IsSimple ℝ (Tangent G₂)]
      {I J I' V W V' W' Y V'' Y' : Type} [Finite I] [Finite J] [Nonempty J]
      [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
      [AddCommGroup V'] [Module ℝ V'] [AddCommGroup W'] [Module ℝ W']
      [AddCommGroup Y] [Module ℝ Y]
      [AddCommGroup V''] [Module ℝ V'']
      [AddCommGroup Y'] [Module ℝ Y']
      (P : RootPairing I ℝ V W) (Q : RootPairing J ℝ V' W')
      [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
      [Q.IsCrystallographic] [Q.IsReduced] [Q.IsIrreducible]
      (Δ : P.Base) (Δ' : Q.Base) (s : Δ'.support ↪ Δ.support)
      (hpair : ∀ i j : Δ'.support, Q.pairingIn ℤ i j = P.pairingIn ℤ (s i) (s j))
      (B : P.RootPositiveForm ℤ) (B' : Q.RootPositiveForm ℤ)
      (b₁ : (IsKilling.rootSystem a₁).Base) (b₂ : (IsKilling.rootSystem a₂).Base)
      (v₁ : Δ'.support ≃ b₁.support) (v₂ : Δ'.support ≃ b₂.support)
      (P' : RootPairing I' ℝ Y' Y) (e : I' → I)
      (v : Δ'.support → I') (hv : ∀ i, e (v i) = (s i).val)
      (hpair₂ : ∀ i j, (IsKilling.rootSystem a₂).pairing (v₂ i) (v₂ j) =
        P'.pairing (v i) (v j))
      (D : Y →ₗ[ℝ] W) (D₁ : a₁ →ₗ[ℝ] W')
      (k l : I' → ℝ)
      (hcoroot : ∀ i, D (P'.coroot i) = k i • P.coroot (e i))
      (hroot : ∀ i x, P.toLinearMap (P.root (e i)) (D x) =
        l i * P'.toLinearMap (P'.root i) x)
      (c : W ≃ₗ[ℝ] V) (c' : Y ≃ₗ[ℝ] V')
      (c_H : W' ≃ₗ[ℝ] V'')
      (d_H : V'' →ₗ[ℝ] V) (d_H' : Model A₂ →ₗ[ℝ] V')
      (hu₁ : ∀ i : Δ'.support, d_H (c_H (Q.coroot i)) = c (P.coroot (s i)))
      (hu₂ : ∀ i : Δ'.support,
        d_H' (c₂ ((IsKilling.rootSystem a₂).coroot (v₂ i))) = c' (P'.coroot (v i))),
    let covered := ∃ i : Δ'.support, P.IsG2 ∨ ∀ k, B.rootLength k ≤ B.rootLength (s i)
    let d (i : Δ.support) : ℝ :=
      if P.IsG2 ∨ ∀ k, B.rootLength k ≤ B.rootLength i then 2 else 1
    let d₁ (i : Δ'.support) : ℝ :=
      if covered ∧ (Q.IsG2 ∨ ∀ k, B'.rootLength k ≤ B'.rootLength i) then 2 else 1
    (∀ i : Δ'.support, k (v i) = d (s i)) →
    (∀ i j : Δ'.support, d₁ i * (IsKilling.rootSystem a₁).pairing (v₁ i) (v₁ j) =
      d₁ j * Q.pairing i j) →
    (∀ i : Δ'.support, D₁ ((IsKilling.rootSystem a₁).coroot (v₁ i)) = d₁ i • Q.coroot i) →
    let roots₁ := (Finset.univ.filter (fun α : a₁.root ↦ 0 < α.1 Y₁)).image
      (fun α ↦ (α.1 : a₁ →ₗ[ℝ] ℝ).comp c₁.symm.toLinearMap)
    let roots₂ := (Finset.univ.filter (fun α : a₂.root ↦ 0 < α.1 Y₂)).image
      (fun α ↦ (α.1 : a₂ →ₗ[ℝ] ℝ).comp c₂.symm.toLinearMap)
    let D_norm := c.toLinearMap.comp (D.comp c'.symm.toLinearMap)
    let D_ref := c_H.toLinearMap.comp (D₁.comp c₁.symm.toLinearMap)
    ∃ F : Model A₂ ≃ₗ[ℝ] Model A₁,
      D_norm.comp d_H' = d_H.comp (D_ref.comp F.toLinearMap) ∧
      ∀ ν : Model A₁ →ₗ[ℝ] ℂ,
        SphericalPrincipalSeriesUnitarizable (F := Model G₁) Q₁ K₁ m₁ log₁ roots₁ ν ↔
          SphericalPrincipalSeriesUnitarizable (F := Model G₂) Q₂ K₂ m₂ log₂ roots₂ (ν.comp F.toLinearMap) := by
  intro A₁ A₂ Q₁ Q₂ K₁ K₂
    _ _ _ _ I J I' V W V' W' Y V'' Y' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    P Q _ _ _ _ _ _ Δ Δ' s hpair B B' b₁ b₂ v₁ v₂ P' e' v hv hpair₂ D D₁ k l hcoroot hroot
    c c' c_H d_H d_H' hu₁ hu₂ covered d d₁ hscale h₁ hD₁ roots₁ roots₂ D_norm D_ref
  obtain ⟨h₂, hD⟩ := associatedLevi_scaled_pairing_and_restriction
    P P' (IsKilling.rootSystem a₂) e' D k l hcoroot hroot (fun i ↦ (s i).val) v
    (fun i ↦ (v₂ i).val) hv hpair₂ c' c₂ d_H' hu₂
  let u₁ := c.symm.toLinearMap.comp (d_H.comp c_H.toLinearMap)
  let u₂ := c'.symm.toLinearMap.comp (d_H'.comp c₂.toLinearMap)
  have hu₁' (i : Δ'.support) : u₁ (Q.coroot i) = P.coroot (s i) := by
    change c.symm (d_H (c_H (Q.coroot i))) = _
    rw [hu₁, c.symm_apply_apply]
  have hd₁ : c.toLinearMap.comp (u₁.comp c_H.symm.toLinearMap) = d_H := by
    apply LinearMap.ext
    intro x
    change c (c.symm (d_H (c_H (c_H.symm x)))) = d_H x
    rw [c.apply_symm_apply, c_H.apply_symm_apply]
  have hd₂ : c'.toLinearMap.comp (u₂.comp c₂.symm.toLinearMap) = d_H' := by
    apply LinearMap.ext
    intro x
    change c' (c'.symm (d_H' (c₂ (c₂.symm x)))) = d_H' x
    rw [c'.apply_symm_apply, c₂.apply_symm_apply]
  obtain ⟨e, hmap, hcartan⟩ := exists_linearLeviFactor_lieEquiv_and_normalized_square
    P Q Δ Δ' s hpair B B' b₁ b₂ v₁ v₂ u₁ u₂ D D₁ c c' c_H c₂ c₁ hu₁'
    (fun i j ↦ by simpa only [hscale] using h₂ i j) h₁
    (fun i ↦ by
      change D (c'.symm (d_H' (c₂ ((IsKilling.rootSystem a₂).coroot (v₂ i))))) =
        d (s i) • P.coroot (s i)
      rw [← hscale i]
      exact hD i) hD₁
  let F := c₂.symm.trans ((e.ofSubalgebras a₁ a₂ hmap).symm.toLinearEquiv.trans c₁)
  exact ⟨F, by simpa only [hd₁, hd₂] using hcartan,
    original_geometric_sphericalComparison_of_borelFactorizations
      G₁ G₂ T₁ B₁ T₂ B₂ θ₁ θ₂ a₁ a₂ Y₁ Y₂ c₁ c₂ m₁ m₂ log₁ log₂ hGeom₁ hGeom₂ e hmap⟩

end Langlands.RealCoveringGroups
