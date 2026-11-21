import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalPairedCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalMatrixGraph
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupLieStructure
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-! # The odd orthogonal matrix realization on the original identity component -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieAlgebra.Orthogonal LieModule Matrix
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure
attribute [local instance] isCartanSubalgebra_typeBDiagonalCartan
  isTriangularizable_typeBDiagonalCartan LieRing.ofAssociativeRing
attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

local notation "R" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "IG" G:arg => 𝓘(ℝ, E G)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom]

local notation "𝔤" => GroupLieAlgebra (IG G) (Sℝ ⟶ G.X)
local instance typeBOriginalMatrixTopologicalGroup : IsTopologicalGroup (Sℝ ⟶ G.X) :=
  topologicalGroup_of_lieGroup (IG G) ∞
local instance typeBOriginalMatrixFinite : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ (E G))
local instance (priority := 2000) typeBOriginalMatrixTopology
    (J : Type) [Fintype J] : TopologicalSpace (Matrix J J ℝ) :=
  let n : NormedAddCommGroup (Matrix J J ℝ) := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The original connected real group of split odd orthogonal Lie type
admits a determinant-one matrix realization whose differential matches
its original Cartan, Cartan involution, and split root evaluations.

Blueprint: unitary_shimura.type_b_original_cartan
-/
theorem exists_typeBMatrixHom_on_originalIdentityComponent
    [IsKilling ℝ 𝔤] (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (Sℝ ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (IG G) (IG G) ∞ θ) (hi : ContMDiff (IG G) (IG G) ∞ θ.symm)
    {r : ℕ} (hr : 0 < r) (e₀ : typeB (Fin r) ℝ ≃ₗ⁅ℝ⁆ 𝔤)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤)) :
    let J := Fin r
    let M := Matrix ((Unit ⊕ J) ⊕ J) ((Unit ⊕ J) ⊕ J) ℝ
    let B := indefiniteDiagonal (Unit ⊕ J) J ℝ
    let a₀ : LieSubalgebra ℝ (typeB J ℝ) := typeBDiagonalCartan
    let C := Subgroup.connectedComponentOfOne (Sℝ ⟶ G.X)
    let : LocallyConnectedSpace (Sℝ ⟶ G.X) := ChartedSpace.locallyConnectedSpace (E G) _
    let : Fact (IsOpen (C : Set (Sℝ ⟶ G.X))) := ⟨isOpen_connectedComponent⟩
    let di := LieGroups.homLieDifferential (I := IG G) (J := IG G) C.subtype
    ∃ (f : C →* Mˣ) (hf : ContMDiff (IG G) 𝓘(ℝ, M) ∞ f)
      (d : 𝔤 ≃ₗ⁅ℝ⁆ so' (Unit ⊕ J) J ℝ) (x : a ≃ₗ[ℝ] (J → ℝ))
      (u : a.root ≃ a₀.root),
      (∀ g : C, (f g : M)ᵀ * B * (f g : M) = B ∧ (f g : M).det = 1) ∧
      (∀ X, matrixGroupLieDifferential f hf X = (d (di X) : M)) ∧
      (∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ) ∧
      (∀ H : a, (d (H : 𝔤) : M) =
        Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal Function.Embedding.inr (x H))
          (orthogonalProductSplitDiagonal Function.Embedding.inr (x H))ᵀ 0) ∧
      ∀ (α : a.root) (H : a), α.1 H = (u α).1 (typeBDiagonalLinearEquiv (-(x H))) := by
  classical
  intro J M B a₀ C _ _ di
  let : ConnectedSpace C := by
    change ConnectedSpace (connectedComponent (1 : Sℝ ⟶ G.X))
    exact isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let O : TopologicalSpace.Opens (Sℝ ⟶ G.X) := ⟨(C : Set _), isOpen_connectedComponent⟩
  have hC : IsLocalDiffeomorph (IG G) (IG G) ∞ (C.subtype : C → (Sℝ ⟶ G.X)) :=
    TauCeti.isLocalDiffeomorph_subtype_val (U := O)
  let p := LieGroups.homLieHom C.subtype hC.contMDiff
  have hp : Function.Bijective p := (hC.mfderivToContinuousLinearEquiv (by simp) 1).bijective
  let e := LieEquiv.ofBijective p hp
  obtain ⟨d, x, u, hθd, hd, hu⟩ :=
    exists_typeBPairedLieEquiv_matching_originalCartan G ϑ hϑ θ hθ hc hs hi e₀ a ha
  let s : (Unit ⊕ J) ⊕ J → ℝ := Sum.elim (fun _ ↦ 1) fun _ ↦ -1
  have hn : 2 < Fintype.card ((Unit ⊕ J) ⊕ J) := by
    simp only [Fintype.card_sum, Fintype.card_unit, J, Fintype.card_fin]
    omega
  have ho : Odd (Fintype.card ((Unit ⊕ J) ⊕ J)) := by
    refine ⟨r, ?_⟩
    simp only [Fintype.card_sum, Fintype.card_unit, J, Fintype.card_fin]
    omega
  have hsign (i : (Unit ⊕ J) ⊕ J) : s i ≠ 0 := by cases i <;> norm_num [s]
  obtain ⟨f, hf, hform, hfD⟩ :=
    exists_orthogonalMatrixHom_of_odd_diagonal_lieEquiv hn ho s hsign (e.trans d)
  exact ⟨f, hf, d, x, u, hform, hfD, hθd, hd, hu⟩

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- A matrix realization on the original real identity component which
intertwines the given Cartan involution infinitesimally intertwines it
by inverse transpose on the group and preserves the Euclidean form on
the fixed subgroup.

Blueprint: unitary_shimura.type_b_original_cartan
-/
theorem typeBMatrixHom_on_originalIdentityComponent_inverseTranspose
    (θ : MulAut (Sℝ ⟶ G.X))
    (hs : ContMDiff (IG G) (IG G) ∞ θ) (hi : ContMDiff (IG G) (IG G) ∞ θ.symm) (r : ℕ) :
    let J := Fin r
    let M := Matrix ((Unit ⊕ J) ⊕ J) ((Unit ⊕ J) ⊕ J) ℝ
    let C := Subgroup.connectedComponentOfOne (Sℝ ⟶ G.X)
    let : LocallyConnectedSpace (Sℝ ⟶ G.X) := ChartedSpace.locallyConnectedSpace (E G) _
    let : Fact (IsOpen (C : Set (Sℝ ⟶ G.X))) := ⟨isOpen_connectedComponent⟩
    let di := LieGroups.homLieDifferential (I := IG G) (J := IG G) C.subtype
    ∀ (f : C →* Mˣ) (hf : ContMDiff (IG G) 𝓘(ℝ, M) ∞ f)
      (d : 𝔤 ≃ₗ⁅ℝ⁆ so' (Unit ⊕ J) J ℝ),
      (∀ X, matrixGroupLieDifferential f hf X = (d (di X) : M)) →
      (∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ) →
      (∀ g : C, ∃ hg : θ g.val ∈ C, (f ⟨θ g.val, hg⟩ : M) = (↑((f g)⁻¹) : M)ᵀ) ∧
      ∀ g : C, θ g.val = g.val → (f g : M)ᵀ * (f g : M) = 1 := by
  classical
  intro J M C _ _ di f hf d hd hneg
  let : ConnectedSpace C := by
    change ConnectedSpace (connectedComponent (1 : Sℝ ⟶ G.X))
    exact isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let O : TopologicalSpace.Opens (Sℝ ⟶ G.X) := ⟨(C : Set _), isOpen_connectedComponent⟩
  have hC : ContMDiff (IG G) (IG G) ∞ (C.subtype : C → (Sℝ ⟶ G.X)) :=
    (TauCeti.isLocalDiffeomorph_subtype_val (U := O)).contMDiff
  have hmem (g : C) : θ g.val ∈ C := by
    change θ g.val ∈ connectedComponent (1 : Sℝ ⟶ G.X)
    simpa only [map_one] using hs.continuous.mapsTo_connectedComponent
      (1 : Sℝ ⟶ G.X) g.property
  let θC : C →* C := (θ.toMonoidHom.comp C.subtype).codRestrict C hmem
  have hθC : ContMDiff (IG G) (IG G) ∞ θC :=
    (ContMDiff.subtypeVal_comp_iff O _).mp (hs.comp hC)
  have hcomm (X : GroupLieAlgebra (IG G) C) :
      di (LieGroups.homLieDifferential (I := IG G) (J := IG G) θC X) =
        mulAutDifferential θ hs hi (di X) := by
    calc
      _ = LieGroups.homLieDifferential (I := IG G) (J := IG G) (C.subtype.comp θC) X := by
        rw [LieGroups.homLieDifferential_comp θC C.subtype hθC hC]
        rfl
      _ = LieGroups.homLieDifferential (I := IG G) (J := IG G)
          (θ.toMonoidHom.comp C.subtype) X := rfl
      _ = _ := by
        rw [LieGroups.homLieDifferential_comp C.subtype θ.toMonoidHom hC hs]
        rfl
  have hD (X : GroupLieAlgebra (IG G) C) :
      matrixGroupLieDifferential f hf
        (LieGroups.homLieDifferential (I := IG G) (J := IG G) θC X) =
          -(matrixGroupLieDifferential f hf X)ᵀ := by
    rw [hd, hcomm, hneg, hd]
  have hglobal := matrixGroupHom_inverseTranspose_of_differential f hf θC hθC hD
  refine ⟨fun g ↦ ⟨hmem g, hglobal g⟩, ?_⟩
  intro g hg
  have he : θC g = g := Subtype.ext hg
  have hinv := congrArg Matrix.transpose (hglobal g)
  rw [he, Matrix.transpose_transpose] at hinv
  rw [hinv, Units.inv_mul]

end Langlands.RealCoveringGroups
