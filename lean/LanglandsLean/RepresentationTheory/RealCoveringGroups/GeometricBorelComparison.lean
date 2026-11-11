import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedMatrixRepresentation
import LanglandsLean.AlgebraicGroups.ReductiveGroups.GeometricSubgroups

/-!
# Geometric Borel maximality and the original real subgroup

The actual complexification of a smooth geometrically connected real
subgroup is a connected solvable candidate when its complex-valued points
are solvable. Geometric Borel maximality and reflection of original
subgroup inclusion then give equality over the real field.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups
open scoped CategoryTheory.MonObj MonoidalCategory

namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "CC" => CommRingCat.of ℂ
local notation "bRC" => Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))

local instance geometricBorelComparisonAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

private def complexSelfSourceIso : specOver ℂ ℂ ≅ 𝟙_ (Over (Spec CC)) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ))
    rw [show algebraMap ℂ ℂ = RingHom.id ℂ from rfl, CommRingCat.ofHom_id, Spec.map_id])

set_option backward.isDefEq.respectTransparency false in
private theorem complexifiedSubgroup_arrow
    (G : Grp (Over (Spec RR))) (P : Subobject G) :
    (baseChangeSubgroupIso bRC G P).hom ≫ ((Over.pullback bRC).mapGrp).map P.arrow =
      (baseChangeSubgroup bRC G P).arrow := by
  let : Mono P.arrow.hom.hom := inferInstanceAs (Mono ((Grp.forget _).map P.arrow))
  let : Mono ((Over.pullback bRC).map P.arrow.hom.hom) := inferInstance
  let : Mono (((Over.pullback bRC).mapGrp).map P.arrow) :=
    (Grp.forget _).mono_of_mono_map
      (inferInstanceAs (Mono ((Over.pullback bRC).map P.arrow.hom.hom)))
  unfold baseChangeSubgroupIso baseChangeSubgroup
  exact Subobject.underlyingIso_hom_comp_eq_mk _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- A smooth connected real algebraic subgroup with solvable complex
points is a smooth connected solvable subgroup after actual complexification.

Blueprint: unitary_shimura.borel_cartan_comparison
-/
theorem isSmoothConnectedSolvableSubgroup_complexification
    (G : Grp (Over (Spec RR))) (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    [IsAffine (P : Grp (Over (Spec RR))).X.left]
    [Smooth (P : Grp (Over (Spec RR))).X.hom]
    [GeometricallyConnected (P : Grp (Over (Spec RR))).X.hom]
    (hsolv : Group.IsSolvable (specOver ℝ ℂ ⟶ (P : Grp (Over (Spec RR))).X)) :
    IsSmoothConnectedSolvableSubgroup ((Over.pullback bRC).mapGrp.obj G)
      (baseChangeSubgroup bRC G P) := by
  let F := Over.pullback bRC
  let A := (P : Grp (Over (Spec RR)))
  let AC := F.mapGrp.obj A
  let Q := (baseChangeSubgroup bRC G P : Grp (Over (Spec CC)))
  let e := baseChangeSubgroupIso bRC G P
  let : IsAffineHom A.X.hom := isAffineHom_of_isAffine _
  let : IsAffine AC.X.left := inferInstanceAs (IsAffine (pullback A.X.hom bRC))
  let : Smooth AC.X.hom := inferInstanceAs (Smooth (pullback.snd A.X.hom bRC))
  let : GeometricallyConnected AC.X.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd A.X.hom bRC))
  let : IsIso e.hom.hom.hom.left := inferInstanceAs
    (IsIso (((Grp.forget (Over (Spec CC))) ⋙ Over.forget (Spec CC)).map e.hom))
  let : IsAffine Q.X.left := isAffine_of_isAffineHom e.hom.hom.hom.left
  have hsm : Smooth Q.X.hom := by
    rw [← e.hom.hom.hom.w]
    infer_instance
  have hconn : GeometricallyConnected Q.X.hom := by
    rw [← e.hom.hom.hom.w]
    rw [MorphismProperty.cancel_left_of_respectsIso (P := @GeometricallyConnected)
      e.hom.hom.hom.left]
    exact inferInstanceAs (GeometricallyConnected AC.X.hom)
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let φ := (F.map P.arrow.hom.hom).left
  have hs : φ ≫ pullback.snd G.X.hom bRC = pullback.snd A.X.hom bRC := by
    simp [φ, F, A, Over.pullback_map_left]
  have hf : φ ≫ pullback.fst G.X.hom bRC =
      pullback.fst A.X.hom bRC ≫ P.arrow.hom.hom.left := by
    simp [φ, F, A, Over.pullback_map_left]
  have hpull := IsPullback.of_right (h₁₁ := φ) (h₂₁ := P.arrow.hom.hom.left) (by
    rw [hs, Over.w P.arrow.hom.hom]
    exact (IsPullback.of_hasPullback A.X.hom bRC).flip) hf
      (IsPullback.of_hasPullback G.X.hom bRC).flip
  let : IsClosedImmersion φ := MorphismProperty.of_isPullback
    (P := @IsClosedImmersion) hpull.flip hP
  have hclosed : IsClosedSubgroupScheme (F.mapGrp.obj G) (baseChangeSubgroup bRC G P) := by
    have he := congrArg (fun f ↦ f.hom.hom.left) (complexifiedSubgroup_arrow G P)
    simp only [Grp.comp_hom_hom, Over.comp_left] at he
    change IsClosedImmersion (baseChangeSubgroup bRC G P).arrow.hom.hom.left
    rw [← he]
    change IsClosedImmersion (e.hom.hom.hom.left ≫ φ)
    infer_instance
  let : Group.IsSolvable (specOver ℝ ℂ ⟶ A.X) := hsolv
  have hACsolv : Group.IsSolvable (𝟙_ (Over (Spec CC)) ⟶ (F.mapGrp.obj A).X) :=
    Group.isSolvable_of_surjective (f := (complexPointMulEquiv A).toMonoidHom)
      (complexPointMulEquiv A).surjective
  let ePoints := ((yonedaGrp.mapIso e).app (op (𝟙_ (Over (Spec CC))))).groupIsoToMulEquiv
  have hQunit : Group.IsSolvable (𝟙_ (Over (Spec CC)) ⟶ Q.X) :=
    @Group.isSolvable_of_isSolvable_injective _ _ _ _ ePoints.toMonoidHom
      ePoints.injective hACsolv
  let eSource := ((yonedaGrp.obj Q).mapIso complexSelfSourceIso.op).groupIsoToMulEquiv
  have hQsolv : Group.IsSolvable (specOver ℂ ℂ ⟶ Q.X) :=
    @Group.isSolvable_of_surjective _ _ _ _ eSource.toMonoidHom eSource.surjective hQunit
  let : Smooth Q.X.hom := hsm
  exact ⟨⟨hclosed, hsm, isAffineHom_of_isAffine _, inferInstance, hconn⟩, hQsolv⟩

set_option backward.isDefEq.respectTransparency false in
/-- A smooth geometrically connected real subgroup with solvable complex
points equals the original geometric Borel whenever it contains that Borel.

Blueprint: unitary_shimura.borel_cartan_comparison
-/
theorem eq_geometricBorel_of_le_of_isSolvable_complexPoints
    (G : Grp (Over (Spec RR))) [IsAffine G.X.left] (B P : Subobject G)
    (hB : IsGeometricBorelSubgroup ℝ ℂ G B) (hBclosed : IsClosedSubgroupScheme G B)
    (hPclosed : IsClosedSubgroupScheme G P)
    [IsAffine (P : Grp (Over (Spec RR))).X.left]
    [Smooth (P : Grp (Over (Spec RR))).X.hom]
    [GeometricallyConnected (P : Grp (Over (Spec RR))).X.hom]
    (hsolv : Group.IsSolvable (specOver ℝ ℂ ⟶ (P : Grp (Over (Spec RR))).X))
    (hBP : B ≤ P) : B = P := by
  have hP := isSmoothConnectedSolvableSubgroup_complexification G P hPclosed hsolv
  have hle := baseChangeSubgroup_complex_mono G B P hBP
  have hmax : baseChangeSubgroup bRC G P ≤ baseChangeSubgroup bRC G B := hB.2.2 hP hle
  exact le_antisymm hBP (subgroupScheme_le_of_complexification_le G P B hBclosed hmax)

set_option backward.isDefEq.respectTransparency false in
/-- The original real-point group of a geometric Borel is solvable.

Blueprint: unitary_shimura.borel_cartan_comparison
-/
theorem isSolvable_realPoints_of_geometricBorel
    (G : Grp (Over (Spec RR))) (B : Subobject G)
    (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    [IsAffine (B : Grp (Over (Spec RR))).X.left] :
    Group.IsSolvable (specOver ℝ ℝ ⟶ (B : Grp (Over (Spec RR))).X) := by
  let A := (B : Grp (Over (Spec RR)))
  let Q := (baseChangeSubgroup bRC G B : Grp (Over (Spec CC)))
  let F := Over.pullback bRC
  let e := baseChangeSubgroupIso bRC G B
  have hQsolv : Group.IsSolvable (specOver ℂ ℂ ⟶ Q.X) := hB.2.1.2
  let ePoints := ((yonedaGrp.mapIso e).app (op (specOver ℂ ℂ))).groupIsoToMulEquiv
  have hACsolv : Group.IsSolvable (specOver ℂ ℂ ⟶ (F.mapGrp.obj A).X) :=
    @Group.isSolvable_of_surjective _ _ _ _ ePoints.toMonoidHom ePoints.surjective hQsolv
  let eSource := ((yonedaGrp.obj (F.mapGrp.obj A)).mapIso
    complexSelfSourceIso.op).groupIsoToMulEquiv
  have hACunit : Group.IsSolvable (𝟙_ (Over (Spec CC)) ⟶ (F.mapGrp.obj A).X) :=
    @Group.isSolvable_of_isSolvable_injective _ _ _ _ eSource.toMonoidHom
      eSource.injective hACsolv
  exact @Group.isSolvable_of_isSolvable_injective _ _ _ _ (realPointComplexificationHom A)
    (realPointComplexificationHom_injective A) hACunit

end Langlands.RealCoveringGroups
