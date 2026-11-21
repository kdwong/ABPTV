import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanCentralizerGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticDiagonalExponential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCOriginalCompactImage

/-! # The split Cartan on the symplectic graph

Home node: unitary_shimura.symplectic_matrix_cartan.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Scheme LieAlgebra LieGroups LieModule Matrix TauCeti
open Langlands.AlgebraicGeometry Langlands.Tori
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

local instance (priority := 2000) graphCartanMatrixTopology : TopologicalSpace M :=
  let n : NormedAddCommGroup M := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

local instance graphCartanMatrixComplete : CompleteSpace M := FiniteDimensional.complete ℝ M

local instance graphCartanRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The matrix inverse image of the diagonal subgroup is the inverse image
of the centralizer of the exponentials of the corresponding Lie subalgebra.

Blueprint: unitary_shimura.symplectic_matrix_cartan
-/
theorem symplecticGraph_comap_diagonal_eq_comap_expCentralizer
    (p : G →* G') (hp : ContMDiff I J ∞ p)
    (hsurj : Function.Surjective (homLieDifferential (I := I) (J := J) p))
    (f : G →* Mˣ) (hf : ContMDiff I Iₘ ∞ f)
    (F : G →* Matrix.symplecticGroup Idx ℝ) (hF : ∀ x, (F x : M) = (f x : M))
    (d : GroupLieAlgebra J G' ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (hD : ∀ X, matrixGroupLieDifferential f hf X = (d (homLieDifferential (I := I) (J := J) p X) : M))
    (a : LieSubalgebra ℝ (GroupLieAlgebra J G')) (ha : ∀ Y, Y ∈ a ↔ (d Y : M).IsDiag) :
    (symplecticDiagonalMatrixSubgroup Idx).comap F =
      (Subgroup.centralizer (lieGroupExp (I := J) '' (a : Set (GroupLieAlgebra J G')))).comap p := by
  ext g
  change F g ∈ symplecticDiagonalMatrixSubgroup Idx ↔
    p g ∈ Subgroup.centralizer (lieGroupExp (I := J) '' (a : Set (GroupLieAlgebra J G')))
  rw [mem_symplecticDiagonalMatrixSubgroup_iff_commutes_diagonal_lie]
  have hd (Y : GroupLieAlgebra J G') :
      Commute (F g : M) (d Y : M) ↔ lieAdjoint (I := J) (p g) Y = Y := by
    rw [hF g]
    change ((f g : M) * (d Y : M) = (d Y : M) * (f g : M)) ↔ _
    rw [← (f g).mul_inv_eq_iff_eq_mul, symplecticMatrixHom_conjugation_eq_adjoint p hp hsurj f hf d hD]
    constructor
    · intro h
      exact d.injective (Subtype.ext h)
    · intro h
      rw [h]
  constructor
  · intro h
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨Y, hY, rfl⟩
    have hfix := (hd Y).mp (h (d Y) (d Y).property ((ha Y).mp hY))
    exact Subgroup.mem_centralizer_iff.mp ((mem_centralizer_exp_line_iff Y (p g)).mpr hfix)
      _ ⟨1, by simp only [one_smul]⟩
  · intro h Z hZ hz
    let Y := d.symm ⟨Z, hZ⟩
    have hY : (d Y : M) = Z := congrArg Subtype.val (d.apply_symm_apply ⟨Z, hZ⟩)
    have hYa : Y ∈ a := (ha Y).mpr (hY.symm ▸ hz)
    rw [← hY]
    apply (hd Y).mpr
    apply (mem_centralizer_exp_line_iff Y (p g)).mp
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨t, rfl⟩
    exact Subgroup.mem_centralizer_iff.mp h _ ⟨t • Y, a.smul_mem t hYa, rfl⟩

end General

section OriginalGroup

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure openSubgroupChartedSpace openSubgroupLieGroup

local notation "RR" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Iₐ" G:arg => 𝓘(ℝ, E G)

private abbrev typeCGraphCartanRealMap {Q G : Grp (Over (Spec RR))} (i : Q ⟶ G) :
    (Sℝ ⟶ Q.X) →* (Sℝ ⟶ G.X) := ((yonedaGrp.map i).app (op Sℝ)).hom

variable (G : Grp (Over (Spec RR))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom]

local notation "𝔤" => GroupLieAlgebra (Iₐ G) (Sℝ ⟶ G.X)

local instance typeCGraphCartanTopologicalGroup : IsTopologicalGroup (Sℝ ⟶ G.X) :=
  topologicalGroup_of_lieGroup (Iₐ G) ∞

local instance (priority := 2000) typeCGraphCartanMatrixTopology
    (J : Type) [Fintype J] : TopologicalSpace (Matrix J J ℝ) :=
  let n : NormedAddCommGroup (Matrix J J ℝ) := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5100000 in
/-- On the symplectic graph of the original real identity component,
the two split Cartan subgroups have the same inverse image. The
matrix projection contains the entire diagonal symplectic Cartan.

Blueprint: unitary_shimura.symplectic_matrix_cartan
-/
theorem typeCOriginalSymplecticGraph_comap_cartan_and_diagonal_le_range
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec RR))))
    {r : ℕ} (hr : 0 < r) (θ : MulAut (Sℝ ⟶ G.X))
    (hs : ContMDiff (Iₐ G) (Iₐ G) ∞ θ) (hi : ContMDiff (Iₐ G) (Iₐ G) ∞ θ.symm) :
    let T := (P : Grp (Over (Spec RR)))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    let J := Fin r
    let M := Matrix (J ⊕ J) (J ⊕ J) ℝ
    let L := skewAdjointMatricesLieSubalgebra (Matrix.J J ℝ)
    let C := Subgroup.connectedComponentOfOne (Sℝ ⟶ G.X)
    let : LocallyConnectedSpace (Sℝ ⟶ G.X) := ChartedSpace.locallyConnectedSpace (E G) _
    let : Fact (IsOpen (C : Set (Sℝ ⟶ G.X))) := ⟨isOpen_connectedComponent⟩
    let di := homLieDifferential (I := Iₐ G) (J := Iₐ G) C.subtype
    ∀ (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤],
      (homLieDifferential (I := Iₐ T) (J := Iₐ G)
        (typeCGraphCartanRealMap P.arrow)).toLinearMap.range =
        a.toSubmodule →
      ∀ (d : 𝔤 ≃ₗ⁅ℝ⁆ L) (e : GroupLieAlgebra (Iₐ G) C ≃ₗ⁅ℝ⁆ L),
        (∀ X, X ∈ a ↔ (d X : M).IsDiag) →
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
            (symplecticDiagonalMatrixSubgroup J).comap F =
                (subgroupSchemePoints G P Sℝ).comap (C.subtype.comp p) ∧
              symplecticDiagonalMatrixSubgroup J ≤ F.range := by
  intro T _ _ _ J M L C _ _ di a _ _ ha d e hdiag hθd φ A Iₑ p f dp F hF hD hExp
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
  constructor
  · rw [symplecticGraph_comap_diagonal_eq_comap_expCentralizer p₀ hp₀ hsurj f
      A.contMDiff_targetHom F hF d (fun Y ↦ (hdp Y).symm ▸ hD Y) a hdiag]
    rw [centralizer_splitCartan_exponentials_eq_splitTorus P hP hT a ha]
  · have hK := typeCOriginalSymplecticGraph_image_fixed_eq_compact G hr θ hs hi
      d e hθd A F hF hD hExp
    apply symplecticDiagonalMatrixSubgroup_le_range_of_exp_and_compact F
    · intro g hg
      have hg' : g ∈ F '' {x | θ (p x).val = (p x).val} := hK.symm ▸ hg
      obtain ⟨x, _, hx⟩ := hg'
      exact ⟨x, hx⟩
    · intro Z _
      obtain ⟨Y, _, hY⟩ := hExp (d.symm Z)
      refine ⟨lieGroupExp (I := Iₑ) Y, ?_⟩
      simpa only [one_smul, LieEquiv.apply_symm_apply] using (hY 1).2

end OriginalGroup

end Langlands.RealCoveringGroups
