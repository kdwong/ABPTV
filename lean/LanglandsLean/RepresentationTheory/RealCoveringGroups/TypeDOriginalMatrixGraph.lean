import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDOriginalPairedCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalMatrixGraph
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactComparisonCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupLieStructure
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-! # The even orthogonal matrix graph on the original identity component -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieAlgebra.Orthogonal LieModule LieGroups Matrix
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure
attribute [local instance] isCartanSubalgebra_typeDDiagonalCartan
  isTriangularizable_typeDDiagonalCartan LieRing.ofAssociativeRing
attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

local notation "R" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "IG" G:arg => 𝓘(ℝ, E G)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom]

local notation "𝔤" => GroupLieAlgebra (IG G) (Sℝ ⟶ G.X)
local instance typeDOriginalMatrixTopologicalGroup : IsTopologicalGroup (Sℝ ⟶ G.X) :=
  topologicalGroup_of_lieGroup (IG G) ∞
local instance typeDOriginalMatrixFinite : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ (E G))
local instance (priority := 2000) typeDOriginalMatrixTopology
    (J : Type) [Fintype J] : TopologicalSpace (Matrix J J ℝ) :=
  let n : NormedAddCommGroup (Matrix J J ℝ) := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5200000 in
/-- On the original identity component in even orthogonal rank, the
paired matrix comparison integrates on a finite central graph and
realizes every original exponential line.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem exists_typeDMatrixGraph_on_originalIdentityComponent
    [IsKilling ℝ 𝔤] (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (Sℝ ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (IG G) (IG G) ∞ θ) (hi : ContMDiff (IG G) (IG G) ∞ θ.symm)
    {r : ℕ} (hr : 2 ≤ r) (e₀ : typeD (Fin r) ℝ ≃ₗ⁅ℝ⁆ 𝔤)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤)) :
    let J := Fin r
    let M := Matrix (J ⊕ J) (J ⊕ J) ℝ
    let B := indefiniteDiagonal J J ℝ
    let a₀ : LieSubalgebra ℝ (typeD J ℝ) := typeDDiagonalCartan
    let C := Subgroup.connectedComponentOfOne (Sℝ ⟶ G.X)
    let : LocallyConnectedSpace (Sℝ ⟶ G.X) := ChartedSpace.locallyConnectedSpace (E G) _
    let : Fact (IsOpen (C : Set (Sℝ ⟶ G.X))) := ⟨isOpen_connectedComponent⟩
    let di := LieGroups.homLieDifferential (I := IG G) (J := IG G) C.subtype
    ∃ (d : 𝔤 ≃ₗ⁅ℝ⁆ so' J J ℝ) (d₀ : GroupLieAlgebra (IG G) C ≃ₗ⁅ℝ⁆ so' J J ℝ)
      (x : a ≃ₗ[ℝ] (J → ℝ)) (u : a.root ≃ a₀.root),
      (∀ X, d₀ X = d (di X)) ∧
      (∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ) ∧
      (∀ H : a, (d (H : 𝔤) : M) =
        Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal (Function.Embedding.refl J) (x H))
          (orthogonalProductSplitDiagonal (Function.Embedding.refl J) (x H))ᵀ 0) ∧
      (∀ (α : a.root) (H : a), α.1 H = (u α).1 (typeDDiagonalLinearEquiv (-(x H)))) ∧
      let φ := LieGroups.unitsLieAlgebraEquiv.symm.toLieHom.comp ((so' J J ℝ).incl.comp d₀.toLieHom)
      ∃ S : LieHomomorphismGraphIntegration φ,
        let Iₑ := 𝓘(ℝ, lieSubalgebraModelSubmodule (lieHomomorphismGraph φ))
        let p := S.sourceHom
        let F := S.targetHom
        let dp := LieGroups.homLieDifferential (I := Iₑ) (J := IG G) p
        IsCoveringMap p ∧ Function.Surjective p ∧ p.ker ≤ Subgroup.center S.Carrier ∧ Finite p.ker ∧
        F.ker ≤ Subgroup.center S.Carrier ∧
        (∀ z : S.Carrier, (F z : M)ᵀ * B * (F z : M) = B ∧ (F z : M).det = 1) ∧
        (∀ X, matrixGroupLieDifferential F S.contMDiff_targetHom X = (d (di (dp X)) : M)) ∧
        ∀ X : 𝔤, ∃ Y : GroupLieAlgebra Iₑ S.Carrier,
          di (dp Y) = X ∧ ∀ t : ℝ,
            (p (lieGroupExp (I := Iₑ) (t • Y))).val = lieGroupExp (I := IG G) (t • X) ∧
            (F (lieGroupExp (I := Iₑ) (t • Y)) : M) = NormedSpace.exp (t • (d X : M)) := by
  classical
  intro J M B a₀ C _ _ di
  let : ConnectedSpace C := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let : CompleteSpace (E G) := FiniteDimensional.complete ℝ _
  let : CompleteSpace M := FiniteDimensional.complete ℝ _
  let O : TopologicalSpace.Opens (Sℝ ⟶ G.X) := ⟨(C : Set _), isOpen_connectedComponent⟩
  have hC : IsLocalDiffeomorph (IG G) (IG G) ∞ (C.subtype : C → (Sℝ ⟶ G.X)) :=
    TauCeti.isLocalDiffeomorph_subtype_val (U := O)
  let incl := LieGroups.homLieHom C.subtype hC.contMDiff
  let e := LieEquiv.ofBijective incl (hC.mfderivToContinuousLinearEquiv (by simp) 1).bijective
  obtain ⟨d, x, u, hθd, hCoords, hRoots⟩ :=
    exists_typeDPairedLieEquiv_matching_originalCartan G ϑ hϑ θ hθ hc hs hi e₀ a ha
  let d₀ := e.trans d
  let s : J ⊕ J → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  have hn : 2 < Fintype.card (J ⊕ J) := by
    simp only [Fintype.card_sum, J, Fintype.card_fin]
    omega
  have hsign (i : J ⊕ J) : s i ≠ 0 := by cases i <;> norm_num [s]
  obtain ⟨S, hp, hpCenter, hpFinite, _, _, hPreserves, hDiff⟩ :=
    exists_orthogonalMatrixGraph_of_diagonal_lieEquiv hn s hsign d₀
  let φ := LieGroups.unitsLieAlgebraEquiv.symm.toLieHom.comp ((so' J J ℝ).incl.comp d₀.toLieHom)
  let W := lieSubalgebraModelSubmodule (lieHomomorphismGraph φ)
  let Iₑ := 𝓘(ℝ, W)
  let Iₘ := 𝓘(ℝ, M)
  let : CompleteSpace W := FiniteDimensional.complete ℝ _
  let p := S.sourceHom
  let F := S.targetHom
  let dp := LieGroups.homLieDifferential (I := Iₑ) (J := IG G) p
  have hFInjective : Function.Injective (LieGroups.homLieDifferential (I := Iₑ) (J := Iₘ) F) := by
    intro X Y hXY
    change LieGroups.homLieDifferential (I := Iₑ) (J := Iₘ) S.targetHom X =
      LieGroups.homLieDifferential (I := Iₑ) (J := Iₘ) S.targetHom Y at hXY
    have hφ : Function.Injective φ := LieGroups.unitsLieAlgebraEquiv.symm.injective.comp
      (Subtype.val_injective.comp d₀.injective)
    apply S.sourceDifferential_bijective.injective
    apply hφ
    exact (S.differential_relation X).symm.trans (hXY.trans (S.differential_relation Y))
  have hFCenter := ker_le_center_of_injective_homLieDifferential F S.contMDiff_targetHom hFInjective
  refine ⟨d, d₀, x, u, fun _ ↦ rfl, hθd, hCoords, hRoots, S, hp, S.sourceHom_surjective,
    hpCenter, hpFinite, hFCenter, hPreserves, hDiff, fun X ↦ ?_⟩
  obtain ⟨Y, hY⟩ := S.sourceDifferential_bijective.surjective (e.symm X)
  have hdY : di (dp Y) = X := by
    change e (dp Y) = X
    exact (congrArg e hY).trans (e.apply_symm_apply X)
  refine ⟨Y, hdY, fun t ↦ ⟨?_, ?_⟩⟩
  · change C.subtype (p (lieGroupExp (I := Iₑ) (t • Y))) = _
    rw [lieGroupExp_naturality p S.contMDiff_sourceHom,
      lieGroupExp_naturality C.subtype hC.contMDiff, map_smul, map_smul]
    exact congrArg (fun Z : 𝔤 ↦ lieGroupExp (I := IG G) (t • Z)) hdY
  · rw [lieGroupExp_naturality F S.contMDiff_targetHom, units_val_lieGroupExp]
    change NormedSpace.exp (matrixGroupLieDifferential F S.contMDiff_targetHom (t • Y)) = _
    rw [hDiff]
    change NormedSpace.exp ((d (di (dp (t • Y))) : so' J J ℝ) : M) = _
    rw [map_smul, map_smul, hdY, map_smul]
    rfl

end Langlands.RealCoveringGroups
