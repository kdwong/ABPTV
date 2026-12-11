import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixGroupLieDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanCentralizerGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAMatrixDiagonalCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOriginalMatrixGraph

/-! # The split Cartan on the real special linear graph -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Scheme Matrix LieGroups LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

section General

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

local notation "Mat" => Matrix Idx Idx ℝ
local notation "SL" => Matrix.SpecialLinearGroup Idx ℝ
local notation "𝔰𝔩" => SpecialLinear.sl Idx ℝ
local notation "Iₘ" => 𝓘(ℝ, Mat)

/-- In the real special linear group, centralizing the trace-zero diagonal
Lie subalgebra is equivalent to belonging to the full diagonal Cartan.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem mem_specialLinearDiagonalCartan_iff_commutes_diagonal_lie (g : SL) :
    g ∈ specialLinearDiagonalCartan Idx ↔
      ∀ X : Mat, X ∈ 𝔰𝔩 → X.IsDiag → Commute (g : Mat) X := by
  constructor
  · rintro ⟨v, hv⟩ X _ hX
    rw [hv, ← hX.diagonal_diag]
    exact Matrix.commute_diagonal _ _
  · intro h
    have hdiag : g.val.IsDiag := by
      intro i j hij
      let X : Mat := Matrix.single i i 1 - Matrix.single j j 1
      have ht : X ∈ 𝔰𝔩 := by
        change X.trace = 0
        simp only [X, Matrix.trace_sub, Matrix.trace_single_eq_same, sub_self]
      have hX : X.IsDiag := by
        dsimp only [X]
        rw [← Matrix.diagonal_single, ← Matrix.diagonal_single]
        exact (Matrix.isDiag_diagonal _).sub (Matrix.isDiag_diagonal _)
      have hi : X i i = 1 := by simp [X, hij.symm]
      have hj : X j j = -1 := by simp [X, hij]
      let H : typeAMatrixDiagonalCartan Idx := ⟨X, hX⟩
      have hz : ⁅(H : Mat), (g : Mat)⁆ i j = 0 := by
        change (X * g.val - g.val * X) i j = 0
        rw [← (h X ht hX).eq, sub_self]
        rfl
      rw [typeAMatrixDiagonal_bracket_entry] at hz
      change (X i i - X j j) * g.val i j = 0 at hz
      rw [hi, hj] at hz
      exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
    exact ⟨g.val.diag, hdiag.diagonal_diag.symm⟩

variable {E H G E' H' G' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [Group G'] [TopologicalSpace G'] [ChartedSpace H' G'] [LieGroup J ∞ G']
  [BoundarylessManifold J G'] [T2Space G']

local instance (priority := 2000) typeAGraphCartanMatrixTopology : TopologicalSpace Mat :=
  let n : NormedAddCommGroup Mat := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

local instance typeAGraphCartanMatrixComplete : CompleteSpace Mat := FiniteDimensional.complete ℝ _

set_option backward.isDefEq.respectTransparency false in
/-- The compatible graph differential identifies matrix conjugation
with the adjoint action of the original projection.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem specialLinearMatrixHom_conjugation_eq_adjoint
    (p : G →* G') (hp : ContMDiff I J ∞ p)
    (hsurj : Function.Surjective (homLieDifferential (I := I) (J := J) p))
    (f : G →* Matˣ) (hf : ContMDiff I Iₘ ∞ f)
    (d : GroupLieAlgebra J G' ≃ₗ⁅ℝ⁆ 𝔰𝔩)
    (hD : ∀ X, matrixGroupLieDifferential f hf X = (d (homLieDifferential (I := I) (J := J) p X) : Mat))
    (g : G) (Y : GroupLieAlgebra J G') :
    (f g : Mat) * (d Y : Mat) * (↑((f g)⁻¹) : Mat) =
      (d (lieAdjoint (I := J) (p g) Y) : Mat) := by
  obtain ⟨X, rfl⟩ := hsurj Y
  rw [← homLieDifferential_adjoint p hp, ← hD, ← hD]
  change _ = unitsLieAlgebraEquiv
    (homLieDifferential (I := I) (J := Iₘ) f (lieAdjoint (I := I) g X))
  rw [homLieDifferential_adjoint f hf, unitsLieAlgebraEquiv_lieAdjoint]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- In a compatible matrix realization, commutation with the diagonal Lie
Cartan is equivalent to centralizing its exponentials in the original group. -/
theorem matrixGraph_commutes_diagonal_iff_mem_expCentralizer
    (p : G →* G') (f : G →* Matˣ) {S : LieSubalgebra ℝ Mat}
    (d : GroupLieAlgebra J G' ≃ₗ⁅ℝ⁆ S)
    (hconj : ∀ g Y, (f g : Mat) * (d Y : Mat) * (↑((f g)⁻¹) : Mat) =
      (d (lieAdjoint (I := J) (p g) Y) : Mat))
    (a : LieSubalgebra ℝ (GroupLieAlgebra J G')) (ha : ∀ Y, Y ∈ a ↔ (d Y : Mat).IsDiag)
    (g : G) : (∀ Z : Mat, Z ∈ S → Z.IsDiag → Commute (f g : Mat) Z) ↔
      p g ∈ Subgroup.centralizer (lieGroupExp (I := J) '' (a : Set (GroupLieAlgebra J G'))) := by
  have hd (Y : GroupLieAlgebra J G') :
      Commute (f g : Mat) (d Y : Mat) ↔ lieAdjoint (I := J) (p g) Y = Y := by
    change ((f g : Mat) * (d Y : Mat) = (d Y : Mat) * (f g : Mat)) ↔ _
    rw [← (f g).mul_inv_eq_iff_eq_mul, hconj g Y]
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
    have hY : (d Y : Mat) = Z := congrArg Subtype.val (d.apply_symm_apply ⟨Z, hZ⟩)
    have hYa : Y ∈ a := (ha Y).mpr (hY.symm ▸ hz)
    rw [← hY]
    apply (hd Y).mpr
    apply (mem_centralizer_exp_line_iff Y (p g)).mp
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨t, rfl⟩
    exact Subgroup.mem_centralizer_iff.mp h _ ⟨t • Y, a.smul_mem t hYa, rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- The two projection inverse images agree for the diagonal Cartan
in the matrix realization and the corresponding original centralizer
of the Lie Cartan exponentials.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem specialLinearGraph_comap_diagonal_eq_comap_expCentralizer
    (p : G →* G') (hp : ContMDiff I J ∞ p)
    (hsurj : Function.Surjective (homLieDifferential (I := I) (J := J) p))
    (f : G →* Matˣ) (hf : ContMDiff I Iₘ ∞ f)
    (F : G →* SL) (hF : ∀ x, (F x : Mat) = (f x : Mat))
    (d : GroupLieAlgebra J G' ≃ₗ⁅ℝ⁆ 𝔰𝔩)
    (hD : ∀ X, matrixGroupLieDifferential f hf X = (d (homLieDifferential (I := I) (J := J) p X) : Mat))
    (a : LieSubalgebra ℝ (GroupLieAlgebra J G')) (ha : ∀ Y, Y ∈ a ↔ (d Y : Mat).IsDiag) :
    (specialLinearDiagonalCartan Idx).comap F =
      (Subgroup.centralizer (lieGroupExp (I := J) '' (a : Set (GroupLieAlgebra J G')))).comap p := by
  ext g
  change F g ∈ specialLinearDiagonalCartan Idx ↔ _
  rw [mem_specialLinearDiagonalCartan_iff_commutes_diagonal_lie]
  simpa only [hF, Subgroup.mem_comap] using matrixGraph_commutes_diagonal_iff_mem_expCentralizer p f d
    (specialLinearMatrixHom_conjugation_eq_adjoint p hp hsurj f hf d hD) a ha g

end General

open scoped SpecialLinearCofactor

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup originalRealLieSimplicityT2
  originalRealLieSimplicityRegularity originalRealLieSimplicityAlgClosure
  openSubgroupChartedSpace openSubgroupLieGroup

local notation "R" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Iₐ" G:arg => 𝓘(ℝ, E G)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom]

local notation "𝔤" => GroupLieAlgebra (Iₐ G) (Sℝ ⟶ G.X)

local instance typeAOriginalGraphCartanTopologicalGroup : IsTopologicalGroup (Sℝ ⟶ G.X) :=
  topologicalGroup_of_lieGroup (Iₐ G) ∞

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6500000 in
/-- On the real special linear graph, the inverse images of the
original split Cartan and the determinant-one diagonal Cartan coincide.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem typeAOriginalSpecialLinearGraph_comap_cartan
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R)))) (n : ℕ) :
    let T := (P : Grp (Over (Spec R)))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    let jT : (Sℝ ⟶ T.X) →* (Sℝ ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op Sℝ)).hom
    let Idx := Fin (n + 2)
    let j : Idx := 0
    let Mat := Matrix Idx Idx ℝ
    let SL := Matrix.SpecialLinearGroup Idx ℝ
    let Vₛ := ↥(specialLinearCofactorSpace j)
    let Iₛ := 𝓘(ℝ, Vₛ)
    let L := SpecialLinear.sl Idx ℝ
    let C := Subgroup.connectedComponentOfOne (Sℝ ⟶ G.X)
    let : LocallyConnectedSpace (Sℝ ⟶ G.X) := ChartedSpace.locallyConnectedSpace (E G) _
    let : Fact (IsOpen (C : Set (Sℝ ⟶ G.X))) := ⟨isOpen_connectedComponent⟩
    let di := homLieDifferential (I := Iₐ G) (J := Iₐ G) C.subtype
    ∀ (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤],
      (homLieDifferential (I := Iₐ T) (J := Iₐ G) jT).toLinearMap.range = a.toSubmodule →
      ∀ (d : 𝔤 ≃ₗ⁅ℝ⁆ L) (e : GroupLieAlgebra (Iₐ G) C ≃ₗ⁅ℝ⁆ L)
        (D : GroupLieAlgebra Iₛ SL ≃ₗ⁅ℝ⁆ L),
        (∀ X : 𝔤, X ∈ a ↔ (d X : Mat).IsDiag) →
        (∀ X : GroupLieAlgebra Iₛ SL, (D X : Mat) =
          ((show Vₛ from X) : Mat) - ((show Vₛ from X) : Mat).trace • Matrix.single j j 1) →
        let φ := (e.trans D.symm).toLieHom
        ∀ A : LieHomomorphismGraphIntegration (G := C) (H := SL) (I := Iₐ G) (J := Iₛ) φ,
          let Iₑ := 𝓘(ℝ, lieSubalgebraModelSubmodule (lieHomomorphismGraph φ))
          let p := A.sourceHom
          let F := A.targetHom
          let dp := homLieDifferential (I := Iₑ) (J := Iₐ G) p
          let dF := homLieDifferential (I := Iₑ) (J := Iₛ) F
          (∀ X, D (dF X) = d (di (dp X))) →
          (specialLinearDiagonalCartan Idx).comap F =
            (subgroupSchemePoints G P Sℝ).comap (C.subtype.comp p) := by
  intro T _ _ _ jT Idx j Mat SL Vₛ Iₛ L C _ _ di a _ _ ha d e D hdiag hD φ A Iₑ p F dp dF hrel
  let : CompleteSpace (E G) := FiniteDimensional.complete ℝ _
  let : CompleteSpace Mat := FiniteDimensional.complete ℝ _
  let : CompleteSpace Vₛ := FiniteDimensional.complete ℝ _
  let : CompleteSpace (lieSubalgebraModelSubmodule (lieHomomorphismGraph φ)) :=
    FiniteDimensional.complete ℝ _
  let O : TopologicalSpace.Opens (Sℝ ⟶ G.X) := ⟨(C : Set _), isOpen_connectedComponent⟩
  have hC : IsLocalDiffeomorph (Iₐ G) (Iₐ G) ∞ (C.subtype : C → (Sℝ ⟶ G.X)) :=
    TauCeti.isLocalDiffeomorph_subtype_val (U := O)
  let p₀ := C.subtype.comp p
  have hp₀ : ContMDiff Iₑ (Iₐ G) ∞ p₀ := hC.contMDiff.comp A.contMDiff_sourceHom
  have hdp (X : GroupLieAlgebra Iₑ A.Carrier) :
      homLieDifferential (I := Iₑ) (J := Iₐ G) p₀ X = di (dp X) := by
    rw [homLieDifferential_comp p C.subtype A.contMDiff_sourceHom hC.contMDiff]
    rfl
  have hsurj : Function.Surjective (homLieDifferential (I := Iₑ) (J := Iₐ G) p₀) := by
    rw [show (homLieDifferential (I := Iₑ) (J := Iₐ G) p₀ : _ → _) = di ∘ dp from funext hdp]
    exact (hC.mfderivToContinuousLinearEquiv (by simp) 1).surjective.comp
      A.sourceDifferential_bijective.surjective
  let Iₘ := 𝓘(ℝ, Mat)
  let q : SL →* Matˣ := Matrix.SpecialLinearGroup.toGL
  have hq : ContMDiff Iₛ Iₘ ∞ q := by
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    exact contMDiff_specialLinearCofactor_val j
  have hM (X : GroupLieAlgebra Iₛ SL) :
      matrixGroupLieDifferential q hq X = (D X : Mat) := by
    rw [matrixGroupLieDifferential_apply]
    change mfderiv Iₛ Iₘ (fun g : SL ↦ g.val) (1 : SL) (show Vₛ from X) = _
    rw [mfderiv_specialLinearCofactor_val_one_apply, hD]
  let f := q.comp F
  have hf : ContMDiff Iₑ Iₘ ∞ f := hq.comp A.contMDiff_targetHom
  have hd (X : GroupLieAlgebra Iₑ A.Carrier) :
      matrixGroupLieDifferential f hf X = (d (homLieDifferential (I := Iₑ) (J := Iₐ G) p₀ X) : Mat) := by
    change unitsLieAlgebraEquiv (homLieDifferential (I := Iₑ) (J := Iₘ) (q.comp F) X) = _
    rw [homLieDifferential_comp F q A.contMDiff_targetHom hq]
    change matrixGroupLieDifferential q hq (dF X) = _
    rw [hM, hrel, hdp]
  rw [specialLinearGraph_comap_diagonal_eq_comap_expCentralizer p₀ hp₀ hsurj f hf F
    (fun _ ↦ rfl) d hd a hdiag]
  rw [centralizer_splitCartan_exponentials_eq_splitTorus P hP hT a ha]

end Langlands.RealCoveringGroups
