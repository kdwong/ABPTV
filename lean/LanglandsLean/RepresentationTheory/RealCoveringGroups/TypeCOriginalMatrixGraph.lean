import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCOriginalCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixGraph
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupLieStructure
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-! # The finite symplectic graph of the original real identity component -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieModule Matrix LieGroups
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure LieRing.ofAssociativeRing
  openSubgroupChartedSpace openSubgroupLieGroup

local notation "R" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Iₐ" G:arg => 𝓘(ℝ, E G)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom]

local notation "𝔤" => GroupLieAlgebra (Iₐ G) (Sℝ ⟶ G.X)

local instance typeCOriginalGraphTopologicalGroup : IsTopologicalGroup (Sℝ ⟶ G.X) :=
  topologicalGroup_of_lieGroup (Iₐ G) ∞

local instance (priority := 2000) typeCOriginalGraphMatrixTopology
    (J : Type) [Fintype J] : TopologicalSpace (Matrix J J ℝ) :=
  let n : NormedAddCommGroup (Matrix J J ℝ) := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4100000 in
/-- For the original split group of positive symplectic rank, the
simultaneous Cartan comparison is realized by a matrix homomorphism
on a finite central graph cover of its real identity component.
Each original one-parameter subgroup has the corresponding matrix
exponential on the graph.

Blueprint: unitary_shimura.symplectic_matrix_cartan
-/
theorem exists_typeCSymplecticGraph_on_originalIdentityComponent
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (Sℝ ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (Iₐ G) (Iₐ G) ∞ θ) (hi : ContMDiff (Iₐ G) (Iₐ G) ∞ θ.symm)
    {r : ℕ} (hr : 0 < r) (e₀ : LieAlgebra.Symplectic.sp (Fin r) ℝ ≃ₗ⁅ℝ⁆ 𝔤)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤))
    (hab : ∀ X Y : a, ⁅(X : 𝔤), (Y : 𝔤)⁆ = 0) :
    let J := Fin r
    let M := Matrix (J ⊕ J) (J ⊕ J) ℝ
    let L := skewAdjointMatricesLieSubalgebra (Matrix.J J ℝ)
    let C := Subgroup.connectedComponentOfOne (Sℝ ⟶ G.X)
    let : LocallyConnectedSpace (Sℝ ⟶ G.X) := ChartedSpace.locallyConnectedSpace (E G) _
    let : Fact (IsOpen (C : Set (Sℝ ⟶ G.X))) := ⟨isOpen_connectedComponent⟩
    let di := homLieDifferential (I := Iₐ G) (J := Iₐ G) C.subtype
    ∃ (d : 𝔤 ≃ₗ⁅ℝ⁆ L) (e : GroupLieAlgebra (Iₐ G) C ≃ₗ⁅ℝ⁆ L),
      (∀ X, e X = d (di X)) ∧
      (∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ) ∧
      (∀ X : 𝔤, X ∈ a ↔ (d X : M).IsDiag) ∧
      let φ := unitsLieAlgebraEquiv.symm.toLieHom.comp (L.incl.comp e.toLieHom)
      ∃ A : LieHomomorphismGraphIntegration φ,
        let Iₑ := 𝓘(ℝ, lieSubalgebraModelSubmodule (lieHomomorphismGraph φ))
        let p := A.sourceHom
        let f := A.targetHom
        let dp := homLieDifferential (I := Iₑ) (J := Iₐ G) p
        IsCoveringMap p ∧ p.ker ≤ Subgroup.center A.Carrier ∧ Finite p.ker ∧
        (∀ k : p.ker, (f k.val : M) = 1 ∨ (f k.val : M) = -1) ∧
        ∃ F : A.Carrier →* Matrix.symplecticGroup J ℝ,
          (∀ x, (F x : M) = (f x : M)) ∧
          (∀ X, matrixGroupLieDifferential f A.contMDiff_targetHom X = (d (di (dp X)) : M)) ∧
          ∀ X : 𝔤, ∃ Y : GroupLieAlgebra Iₑ A.Carrier,
            di (dp Y) = X ∧ ∀ t : ℝ,
              (p (lieGroupExp (I := Iₑ) (t • Y))).val = lieGroupExp (I := Iₐ G) (t • X) ∧
              (F (lieGroupExp (I := Iₑ) (t • Y)) : M) = NormedSpace.exp (t • (d X : M)) := by
  intro J M L C _ _ di
  let : ConnectedSpace C := by
    change ConnectedSpace (connectedComponent (1 : Sℝ ⟶ G.X))
    exact isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let O : TopologicalSpace.Opens (Sℝ ⟶ G.X) := ⟨(C : Set _), isOpen_connectedComponent⟩
  have hC : IsLocalDiffeomorph (Iₐ G) (Iₐ G) ∞ (C.subtype : C → (Sℝ ⟶ G.X)) :=
    TauCeti.isLocalDiffeomorph_subtype_val (U := O)
  let i := LieGroups.homLieHom C.subtype hC.contMDiff
  have hib : Function.Bijective i := (hC.mfderivToContinuousLinearEquiv (by simp) 1).bijective
  let eᵢ := LieEquiv.ofBijective i hib
  obtain ⟨d, hθd, hdiag⟩ := exists_typeCLieEquiv_matching_originalCartan G ϑ hϑ θ hθ hc hs hi e₀ a ha hab
  let e := eᵢ.trans d
  refine ⟨d, e, fun _ ↦ rfl, hθd, hdiag, ?_⟩
  obtain ⟨A, hp, hker, hfin, hsign, F, hF, hD, hExp⟩ :=
    exists_symplecticMatrixGraph_of_lieEquiv (⟨0, hr⟩ : J) e
  let φ := unitsLieAlgebraEquiv.symm.toLieHom.comp (L.incl.comp e.toLieHom)
  let Iₑ := 𝓘(ℝ, lieSubalgebraModelSubmodule (lieHomomorphismGraph φ))
  let dp := homLieDifferential (I := Iₑ) (J := Iₐ G) A.sourceHom
  refine ⟨A, hp, hker, hfin, hsign, F, hF, hD, ?_⟩
  intro X
  obtain ⟨Y, hY⟩ := A.sourceDifferential_bijective.surjective (eᵢ.symm X)
  have hdY : di (dp Y) = X := by
    change eᵢ (homLieDifferential (I := Iₑ) (J := Iₐ G) A.sourceHom Y) = X
    rw [hY, eᵢ.apply_symm_apply]
  refine ⟨Y, hdY, fun t ↦ ⟨?_, ?_⟩⟩
  · change C.subtype (A.sourceHom (lieGroupExp (I := Iₑ) (t • Y))) = _
    rw [lieGroupExp_naturality A.sourceHom A.contMDiff_sourceHom,
      lieGroupExp_naturality C.subtype hC.contMDiff, map_smul, map_smul]
    exact congrArg (fun V : 𝔤 ↦ lieGroupExp (I := Iₐ G) (t • V)) hdY
  · rw [hExp]
    change NormedSpace.exp ((d (di (dp (t • Y))) : L) : M) = _
    rw [map_smul, map_smul, hdY, map_smul]
    rfl

end Langlands.RealCoveringGroups
