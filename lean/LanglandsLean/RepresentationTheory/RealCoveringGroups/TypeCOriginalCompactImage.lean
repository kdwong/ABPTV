import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactSymplecticLogarithm
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixCompactImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCOriginalMatrixGraph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-! # The compact image of a symplectic graph

Home node: unitary_shimura.symplectic_matrix_cartan.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieGroups Matrix
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

section General

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
  {E H G E' H' G' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [Group G'] [TopologicalSpace G'] [ChartedSpace H' G'] [LieGroup J ∞ G']
  [BoundarylessManifold J G'] [T2Space G']

local notation "M" => Matrix (Idx ⊕ Idx) (Idx ⊕ Idx) ℝ
local notation "Iₘ" => 𝓘(ℝ, M)
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp Idx ℝ

local instance (priority := 2000) graphCompactImageMatrixTopology : TopologicalSpace M :=
  let n : NormedAddCommGroup M := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

local instance graphCompactImageMatrixComplete : CompleteSpace M := FiniteDimensional.complete ℝ M

local instance graphCompactImageRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A symplectic matrix projection with the prescribed differential and exponential
lifts takes the inverse image of the fixed subgroup onto the standard compact
symplectic subgroup.

Blueprint: unitary_shimura.symplectic_matrix_cartan
-/
theorem symplecticGraph_image_fixed_eq_compact (i₀ : Idx)
    (p : G →* G') (hp : ContMDiff I J ∞ p)
    (hsurj : Function.Surjective (homLieDifferential (I := I) (J := J) p))
    (f : G →* Mˣ) (hf : ContMDiff I Iₘ ∞ f)
    (F : G →* Matrix.symplecticGroup Idx ℝ) (hF : ∀ x, (F x : M) = (f x : M))
    (d : GroupLieAlgebra J G' ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (hD : ∀ X, matrixGroupLieDifferential f hf X = (d (homLieDifferential (I := I) (J := J) p X) : M))
    (θ : MulAut G') (hs : ContMDiff J J ∞ θ) (hi : ContMDiff J J ∞ θ.symm)
    (hθd : ∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ)
    (hexp : ∀ X : GroupLieAlgebra J G', ∃ x : G,
      p x = lieGroupExp (I := J) X ∧ (F x : M) = NormedSpace.exp (d X : M)) :
    F '' {x | θ (p x) = p x} = (symplecticOrthogonalSubgroup Idx : Set _) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    change (F x : M) ∈ Matrix.orthogonalGroup (Idx ⊕ Idx) ℝ
    have hform : (f x : M) ∈ Matrix.symplecticGroup Idx ℝ := by
      rw [← hF x]
      exact (F x).property
    rw [hF x, Matrix.mem_orthogonalGroup_iff']
    exact symplecticMatrixHom_orthogonal_of_fixed_projection i₀ p hp hsurj f hf d hD θ hs hi
      hθd x hform hx
  · intro g hg
    obtain ⟨Z, hZ, heZ⟩ := exists_skewSymplectic_log_of_compact_matrix ⟨g, hg⟩
    let X := d.symm Z
    have hdX : d X = Z := d.apply_symm_apply Z
    have hX : mulAutDifferential θ hs hi X = X := by
      apply d.injective
      apply Subtype.ext
      change (d (mulAutDifferential θ hs hi X) : M) = (d X : M)
      rw [hθd, hdX, hZ, neg_neg]
    obtain ⟨x, hx, hFx⟩ := hexp X
    refine ⟨x, ?_, Subtype.ext ?_⟩
    · change θ (p x) = p x
      rw [hx]
      change θ.toMonoidHom (lieGroupExp (I := J) X) = _
      rw [lieGroupExp_naturality θ.toMonoidHom hs]
      exact congrArg (lieGroupExp (I := J)) hX
    · rw [hFx, hdX]
      exact heZ

end General

section OriginalGroup

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure openSubgroupChartedSpace openSubgroupLieGroup

local notation "R" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Iₐ" G:arg => 𝓘(ℝ, E G)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]

local notation "𝔤" => GroupLieAlgebra (Iₐ G) (Sℝ ⟶ G.X)

local instance typeCCompactImageTopologicalGroup : IsTopologicalGroup (Sℝ ⟶ G.X) :=
  topologicalGroup_of_lieGroup (Iₐ G) ∞

local instance (priority := 2000) typeCCompactImageMatrixTopology
    (J : Type) [Fintype J] : TopologicalSpace (Matrix J J ℝ) :=
  let n : NormedAddCommGroup (Matrix J J ℝ) := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4100000 in
/-- For the finite symplectic graph of the original real identity component,
the matrix image above the fixed points of the original Cartan involution is
the standard compact symplectic subgroup.

Blueprint: unitary_shimura.symplectic_matrix_cartan
-/
theorem typeCOriginalSymplecticGraph_image_fixed_eq_compact
    {r : ℕ} (hr : 0 < r) (θ : MulAut (Sℝ ⟶ G.X))
    (hs : ContMDiff (Iₐ G) (Iₐ G) ∞ θ) (hi : ContMDiff (Iₐ G) (Iₐ G) ∞ θ.symm) :
    let J := Fin r
    let M := Matrix (J ⊕ J) (J ⊕ J) ℝ
    let L := skewAdjointMatricesLieSubalgebra (Matrix.J J ℝ)
    let C := Subgroup.connectedComponentOfOne (Sℝ ⟶ G.X)
    let : LocallyConnectedSpace (Sℝ ⟶ G.X) := ChartedSpace.locallyConnectedSpace (E G) _
    let : Fact (IsOpen (C : Set (Sℝ ⟶ G.X))) := ⟨isOpen_connectedComponent⟩
    let di := homLieDifferential (I := Iₐ G) (J := Iₐ G) C.subtype
    ∀ (d : 𝔤 ≃ₗ⁅ℝ⁆ L) (e : GroupLieAlgebra (Iₐ G) C ≃ₗ⁅ℝ⁆ L),
      (∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ) →
      let φ := unitsLieAlgebraEquiv.symm.toLieHom.comp (L.incl.comp e.toLieHom)
      ∀ A : LieHomomorphismGraphIntegration φ,
        let Iₑ := 𝓘(ℝ, lieSubalgebraModelSubmodule (lieHomomorphismGraph φ))
        let p := A.sourceHom
        let f := A.targetHom
        let dp := homLieDifferential (I := Iₑ) (J := Iₐ G) p
        ∀ (F : A.Carrier →* Matrix.symplecticGroup J ℝ),
          (∀ x, (F x : M) = (f x : M)) →
          (∀ X, matrixGroupLieDifferential f A.contMDiff_targetHom X = (d (di (dp X)) : M)) →
          (∀ X : 𝔤, ∃ Y : GroupLieAlgebra Iₑ A.Carrier,
            di (dp Y) = X ∧ ∀ t : ℝ,
              (p (lieGroupExp (I := Iₑ) (t • Y))).val = lieGroupExp (I := Iₐ G) (t • X) ∧
              (F (lieGroupExp (I := Iₑ) (t • Y)) : M) = NormedSpace.exp (t • (d X : M))) →
          F '' {x | θ (p x).val = (p x).val} = (symplecticOrthogonalSubgroup J : Set _) := by
  intro J M L C _ _ di d e hθd φ A Iₑ p f dp F hF hD hExp
  let O : TopologicalSpace.Opens (Sℝ ⟶ G.X) := ⟨(C : Set _), isOpen_connectedComponent⟩
  have hC : IsLocalDiffeomorph (Iₐ G) (Iₐ G) ∞ (C.subtype : C → (Sℝ ⟶ G.X)) :=
    TauCeti.isLocalDiffeomorph_subtype_val (U := O)
  let p₀ := C.subtype.comp p
  have hp₀ : ContMDiff Iₑ (Iₐ G) ∞ p₀ := hC.contMDiff.comp A.contMDiff_sourceHom
  have hdp (Y : GroupLieAlgebra Iₑ A.Carrier) :
      homLieDifferential (I := Iₑ) (J := Iₐ G) p₀ Y = di (dp Y) := by
    rw [homLieDifferential_comp p C.subtype A.contMDiff_sourceHom hC.contMDiff]
    rfl
  have hsurj : Function.Surjective (homLieDifferential (I := Iₑ) (J := Iₐ G) p₀) := by
    intro X
    obtain ⟨Y, hY, _⟩ := hExp X
    exact ⟨Y, (hdp Y).trans hY⟩
  apply symplecticGraph_image_fixed_eq_compact (⟨0, hr⟩ : J) p₀ hp₀ hsurj f
    A.contMDiff_targetHom F hF d (fun Y ↦ (hdp Y).symm ▸ hD Y) θ hs hi hθd
  intro X
  obtain ⟨Y, _, hY⟩ := hExp X
  refine ⟨lieGroupExp (I := Iₑ) Y, ?_⟩
  change (p (lieGroupExp (I := Iₑ) Y)).val = lieGroupExp (I := Iₐ G) X ∧
    (F (lieGroupExp (I := Iₑ) Y) : M) = NormedSpace.exp (d X : M)
  simpa only [one_smul] using hY 1

end OriginalGroup

end Langlands.RealCoveringGroups
