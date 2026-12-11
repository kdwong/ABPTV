import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialLinearMatrixGraph
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAMatrixCentralRadical
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompatibleSplitCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAlgebraicFiniteCommonCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealLieSimplicity

/-! # The special linear graph of the original type A identity component -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieModule Matrix LieGroups
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped SpecialLinearCofactor

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure LieRing.ofAssociativeRing
  openSubgroupChartedSpace openSubgroupLieGroup
  typeADiagonalLieCartan_isCartan isTriangularizable_typeADiagonalLieCartan

local notation "R" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Iₐ" G:arg => 𝓘(ℝ, E G)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom]

local notation "𝔤" => GroupLieAlgebra (Iₐ G) (Sℝ ⟶ G.X)

local instance typeAOriginalMatrixGraphTopologicalGroup : IsTopologicalGroup (Sℝ ⟶ G.X) :=
  topologicalGroup_of_lieGroup (Iₐ G) ∞

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- The original split Cartan and involution in positive type A rank
admit a common graph realization. The graph covers the original real
identity component with finite central kernel and covers the standard
special linear group. It realizes every prescribed exponential line.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem exists_typeASpecialLinearGraph_on_originalIdentityComponent
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (Sℝ ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (Iₐ G) (Iₐ G) ∞ θ) (hi : ContMDiff (Iₐ G) (Iₐ G) ∞ θ.symm)
    {n : ℕ} (e₀ : SpecialLinear.sl (Fin (n + 2)) ℝ ≃ₗ⁅ℝ⁆ 𝔤)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤))
    (hab : ∀ X Y : a, ⁅(X : 𝔤), (Y : 𝔤)⁆ = 0) :
    let J := Fin (n + 2)
    let j : J := 0
    let M := Matrix J J ℝ
    let SL := Matrix.SpecialLinearGroup J ℝ
    let Vₛ := ↥(specialLinearCofactorSpace j)
    let Iₛ := 𝓘(ℝ, Vₛ)
    let L := SpecialLinear.sl J ℝ
    let C := Subgroup.connectedComponentOfOne (Sℝ ⟶ G.X)
    let : LocallyConnectedSpace (Sℝ ⟶ G.X) := ChartedSpace.locallyConnectedSpace (E G) _
    let : Fact (IsOpen (C : Set (Sℝ ⟶ G.X))) := ⟨isOpen_connectedComponent⟩
    let di := homLieDifferential (I := Iₐ G) (J := Iₐ G) C.subtype
    ∃ (d : 𝔤 ≃ₗ⁅ℝ⁆ L) (e : GroupLieAlgebra (Iₐ G) C ≃ₗ⁅ℝ⁆ L)
      (D : GroupLieAlgebra Iₛ SL ≃ₗ⁅ℝ⁆ L),
      (∀ X, e X = d (di X)) ∧
      (∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ) ∧
      (∀ X : 𝔤, X ∈ a ↔ (d X : M).IsDiag) ∧
      (∀ X : GroupLieAlgebra Iₛ SL, (D X : M) =
        ((show Vₛ from X) : M) - ((show Vₛ from X) : M).trace • Matrix.single j j 1) ∧
      let φ := (e.trans D.symm).toLieHom
      ∃ A : LieHomomorphismGraphIntegration (G := C) (H := SL) (I := Iₐ G) (J := Iₛ) φ,
        let Iₑ := 𝓘(ℝ, lieSubalgebraModelSubmodule (lieHomomorphismGraph φ))
        let p := A.sourceHom
        let F := A.targetHom
        let dp := homLieDifferential (I := Iₑ) (J := Iₐ G) p
        let dF := homLieDifferential (I := Iₑ) (J := Iₛ) F
        IsCoveringMap p ∧ Function.Surjective p ∧ p.ker ≤ Subgroup.center A.Carrier ∧ Finite p.ker ∧
        IsCoveringMap F ∧ Function.Surjective F ∧ F.ker ≤ Subgroup.center A.Carrier ∧
        (∀ X, D (dF X) = d (di (dp X))) ∧
        ∀ X : 𝔤, ∃ Y : GroupLieAlgebra Iₑ A.Carrier,
          di (dp Y) = X ∧ ∀ t : ℝ,
            (p (lieGroupExp (I := Iₑ) (t • Y))).val = lieGroupExp (I := Iₐ G) (t • X) ∧
            (F (lieGroupExp (I := Iₑ) (t • Y)) : M) = NormedSpace.exp (t • (d X : M)) := by
  intro J j M SL Vₛ Iₛ L C _ _ di
  let : ConnectedSpace C := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let O : TopologicalSpace.Opens (Sℝ ⟶ G.X) := ⟨(C : Set _), isOpen_connectedComponent⟩
  have hC : IsLocalDiffeomorph (Iₐ G) (Iₐ G) ∞ (C.subtype : C → (Sℝ ⟶ G.X)) :=
    TauCeti.isLocalDiffeomorph_subtype_val (U := O)
  let i := homLieHom C.subtype hC.contMDiff
  let eᵢ := LieEquiv.ofBijective i (hC.mfderivToContinuousLinearEquiv (by simp) 1).bijective
  let c : LieSubalgebra ℝ L := typeADiagonalLieCartan
  let ξ : L ≃ₗ⁅ℝ⁆ L := specialLinearNegativeTranspose J
  let : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ (SpecialLinear.sl J ℝ))
  let : CompactSpace (cartanFixedSubgroup θ) :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
  have hinv : Function.Involutive θ := by
    have h : ϑ.hom.hom ≫ ϑ.hom.hom = 𝟙 G.X := congrArg (fun g : G ⟶ G ↦ g.hom.hom) hϑ
    intro x; rw [hθ (θ x), hθ x, Category.assoc, h, Category.comp_id]
  have hpos : (cartanForm (derivedLieEquiv ξ)).toQuadraticMap.PosDef :=
    posDef_derived_cartanForm_of_faithful_matrix ξ L.incl Subtype.val_injective (fun _ ↦ rfl)
  obtain ⟨_, _, _, ρ, hρ, hρi, hρθ⟩ := exists_original_algebraic_cartan_realization G ϑ hϑ θ hθ hc
  obtain ⟨_, _, eCartan, _, _, _, hθe, hmap⟩ :=
    exists_original_localLieEquiv_matching_cartan θ hs hi hinv ρ hρ hρi hρθ
      ξ ξ.left_inv hpos c a (fun X ↦ Subtype.ext (congrArg Neg.neg X.property.isSymm)) ha
      (fun X Y ↦ Subtype.ext (matrix_lie_eq_zero_of_isDiag X.property Y.property)) hab e₀
  let d := eCartan.symm
  have hθd (X : 𝔤) : (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ := by
    have h := congrArg eCartan.symm (hθe (eCartan.symm X))
    rw [eCartan.symm_apply_apply, eCartan.apply_symm_apply] at h
    exact congrArg Subtype.val h.symm
  have hdiag (H : 𝔤) : H ∈ a ↔ (d H : M).IsDiag := by
    change H ∈ a ↔ eCartan.symm H ∈ c
    rw [← hmap]
    exact Submodule.mem_map_equiv c.toSubmodule (e := eCartan.toLinearEquiv) (x := H)
  let e := eᵢ.trans d
  obtain ⟨D, hD, A, hp, hsₚ, hzp, hfin, hF, hsF, hzF, hd, hExp⟩ :=
    exists_specialLinearMatrixGraph_of_lieEquiv j e
  let φ := (e.trans D.symm).toLieHom
  let Iₑ := 𝓘(ℝ, lieSubalgebraModelSubmodule (lieHomomorphismGraph φ))
  let dp := homLieDifferential (I := Iₑ) (J := Iₐ G) A.sourceHom
  refine ⟨d, e, D, fun _ ↦ rfl, hθd, hdiag, hD, A, hp, hsₚ, hzp, hfin,
    hF, hsF, hzF, hd, ?_⟩
  intro X
  obtain ⟨Y, hY⟩ := A.sourceDifferential_bijective.surjective (eᵢ.symm X)
  have hdY : di (dp Y) = X := by
    change eᵢ (dp Y) = X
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
