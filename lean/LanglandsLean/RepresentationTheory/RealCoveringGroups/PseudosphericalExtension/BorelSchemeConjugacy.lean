import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedMatrixRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedTorus
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsLocalChart
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelComparison
import LanglandsLean.AlgebraicGeometry.RealPointsClosedImmersion
import LanglandsLean.AlgebraicGroups.ReductiveGroups.GeometricBorelAutomorphism
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelClosedness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanComplexification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.ComplexificationDimension
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.BorelMatrixOrbit
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.CompactBorelExponential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponentialLocal

/-!
# Complex conjugacy of the algebraic Borel subgroups

## Knowledge base

The geometric prerequisites of Proposition 5.2.
-/

section

noncomputable section

open CategoryTheory
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory

namespace Langlands.RealCoveringGroups

section
variable {C : Type*} [Category C] [CartesianMonoidalCategory C] (A : Grp C)

private def conjugationByPoint (g : 𝟙_ C ⟶ A.X) : A.X ⟶ A.X :=
  lift (toUnit A.X ≫ g) (𝟙 A.X) ≫ GrpObj.conj A.X

private theorem comp_conjugationByPoint (g : 𝟙_ C ⟶ A.X) {Y : C} (f : Y ⟶ A.X) :
    f ≫ conjugationByPoint A g = (toUnit Y ≫ g) * f * (toUnit Y ≫ g)⁻¹ := by
  have h : f ≫ toUnit A.X = toUnit Y := (isTerminalTensorUnit (C := C)).hom_ext _ _
  rw [conjugationByPoint, ← Category.assoc, comp_lift, Category.comp_id,
    GrpObj.lift_conj_eq_mul_mul_inv, ← Category.assoc, h]

private instance (g : 𝟙_ C ⟶ A.X) : IsMonHom (conjugationByPoint A g) where
  one_hom := by
    have hη : (1 : 𝟙_ C ⟶ A.X) = η[A.X] := by
      rw [CategoryTheory.Hom.one_def, toUnit_unit, Category.id_comp]
    rw [← hη, comp_conjugationByPoint, mul_one, mul_inv_cancel]
  mul_hom := by
    let x : A.X ⊗ A.X ⟶ A.X := fst A.X A.X
    let y : A.X ⊗ A.X ⟶ A.X := snd A.X A.X
    let c := conjugationByPoint A g
    have hμ : x * y = μ[A.X] := by
      simp only [x, y, CategoryTheory.Hom.mul_def, lift_fst_snd, Category.id_comp]
    have hprod : (x ≫ c) * (y ≫ c) = (c ⊗ₘ c) ≫ μ[A.X] := by
      simp only [x, y, CategoryTheory.Hom.mul_def, lift_fst_comp_snd_comp]
    change μ[A.X] ≫ c = _
    rw [← hprod, ← hμ]
    change (x * y) ≫ conjugationByPoint A g =
      (x ≫ conjugationByPoint A g) * (y ≫ conjugationByPoint A g)
    simp only [comp_conjugationByPoint]
    group

/-- Conjugation by a global point of a group object is an automorphism
of that group object. -/
def conjugationIsoByPoint (g : 𝟙_ C ⟶ A.X) : A ≅ A := by
  have hid (a : 𝟙_ C ⟶ A.X) :
      conjugationByPoint A a ≫ conjugationByPoint A a⁻¹ = 𝟙 A.X := by
    have ha := comp_conjugationByPoint A a (𝟙 A.X)
    rw [Category.id_comp] at ha
    rw [comp_conjugationByPoint, ha, GrpObj.comp_inv]
    group
  refine ⟨Grp.homMk (conjugationByPoint A g), Grp.homMk (conjugationByPoint A g⁻¹), ?_, ?_⟩
  · exact Grp.hom_ext _ _ (hid g)
  · apply Grp.hom_ext
    change conjugationByPoint A g⁻¹ ≫ conjugationByPoint A g = 𝟙 A.X
    simpa only [inv_inv] using hid g⁻¹

/-- On points over a test object, the conjugation morphism conjugates
by the pullback of the given global point. -/
theorem comp_conjugationIsoByPoint_hom (g : 𝟙_ C ⟶ A.X) {Y : C} (f : Y ⟶ A.X) :
    f ≫ (conjugationIsoByPoint A g).hom.hom.hom =
      MulAut.conj (toUnit Y ≫ g) f :=
  comp_conjugationByPoint A g f

end

end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.CartesianMonoidalCategory
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory

namespace Langlands.RealCoveringGroups

local notation "S" => Spec (CommRingCat.of ℝ)
local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "β" => Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))

/-- Conjugation of the complexified group scheme by an original complex
point of the real group. -/
def conjugationIsoOfComplexPoint (G : Grp (Over S)) (z : specOver ℝ ℂ ⟶ G.X) :
    ((Over.pullback β).mapGrp.obj G) ≅ ((Over.pullback β).mapGrp.obj G) :=
  conjugationIsoByPoint ((Over.pullback β).mapGrp.obj G)
    (complexPointMulEquiv G z)

set_option backward.isDefEq.respectTransparency false in
/-- The scheme conjugation induces the original conjugation of points. -/
theorem complexPointMulEquiv_comp_conjugationIsoOfComplexPoint (G : Grp (Over S))
    (z p : specOver ℝ ℂ ⟶ G.X) :
    complexPointMulEquiv G p ≫ (conjugationIsoOfComplexPoint G z).hom.hom.hom =
      complexPointMulEquiv G (z * p * z⁻¹) := by
  unfold conjugationIsoOfComplexPoint
  rw [comp_conjugationIsoByPoint_hom, toUnit_unit,
    Category.id_comp, map_mul, map_mul, map_inv, MulAut.conj_apply]


end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "C" => CommRingCat.of ℂ
local notation "S" => Spec R
local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))
local notation "pt" => specOver ℝ ℝ

private local instance openComplexificationOver (G : Grp (Over S)) : G.X.left.Over S := ⟨G.X.hom⟩
private local instance openComplexificationGrp (G : Grp (Over S)) : GrpObj (G.X.left.asOver S) := G.grp

set_option backward.isDefEq.respectTransparency false in
/-- A nonempty open set of real points of a smooth integral affine real
algebraic group separates regular functions on its complexification. -/
theorem regular_eq_zero_of_vanish_on_open_realPoints_complexification
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom] [IsDomain Γ(G.X.left, ⊤)]
    {U : Set (pt ⟶ G.X)} (hU : @IsOpen _ (realPointsTopology G.X.left) U)
    (hne : U.Nonempty) (a : Γ(((Over.pullback b).obj G.X).left, ⊤))
    (ha : ∀ p ∈ U, (Scheme.ΓSpecIso C).hom ((pointOfComplexification G.X
      (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ p)).left.appTop a) = 0) : a = 0 := by
  let : Smooth (G.X.left ↘ S) := ‹Smooth G.X.hom›
  obtain ⟨r, s, hvan, he⟩ := exists_eval_complexified_point_decomposition G.X a
  have hx (p : pt ⟶ G.X) (hp : p ∈ U) := (he p).symm.trans (ha p hp)
  refine hvan (regular_eq_zero_of_vanish_on_open G.X.left hU hne r ?_)
    (regular_eq_zero_of_vanish_on_open G.X.left hU hne s ?_)
  · intro p hp
    have h := congrArg Complex.re (hx p hp)
    simp [Complex.mul_re] at h
    exact h
  · intro p hp
    have h := congrArg Complex.im (hx p hp)
    simp [Complex.mul_im] at h
    exact h


end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups
open scoped CategoryTheory.MonObj

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "C" => CommRingCat.of ℂ
local notation "S" => Spec R
local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))
local notation "pt" => specOver ℝ ℝ

private local instance complexBorelInclusionOver (H : Grp (Over S)) : H.X.left.Over S := ⟨H.X.hom⟩
private local instance complexBorelInclusionGrp (H : Grp (Over S)) : GrpObj (H.X.left.asOver S) := H.grp

set_option backward.isDefEq.respectTransparency false in
/-- A morphism from the complexification of a smooth integral affine real
group factors through an affine closed immersion if its values on a
nonempty open set of real points factor through that immersion. -/
theorem complexification_factors_of_open_realPoints
    (H : Grp (Over S)) [IsAffine H.X.left] [Smooth H.X.hom] [IsDomain Γ(H.X.left, ⊤)]
    {Q Y : Scheme} [IsAffine Q] [IsAffine Y]
    (i : Q ⟶ Y) [IsClosedImmersion i] (f : ((Over.pullback b).obj H.X).left ⟶ Y)
    {U : Set (pt ⟶ H.X)} (hU : @IsOpen _ (realPointsTopology H.X.left) U)
    (hne : U.Nonempty)
    (hfac : ∀ p ∈ U, ∃ q : Spec C ⟶ Q,
      q ≫ i = (pointOfComplexification H.X
        (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ p)).left ≫ f) :
    ∃ g : ((Over.pullback b).obj H.X).left ⟶ Q, g ≫ i = f := by
  refine affine_factor_of_ker_le i (IsClosedImmersion.isAffine_surjective_of_isAffine i).2 f ?_
  intro a ha
  apply regular_eq_zero_of_vanish_on_open_realPoints_complexification H hU hne
  intro p hp
  obtain ⟨q, hq⟩ := hfac p hp
  let z : Spec C ⟶ ((Over.pullback b).obj H.X).left :=
    (pointOfComplexification H.X (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ p)).left
  change (Scheme.ΓSpecIso C).hom (z.appTop (f.appTop a)) = 0
  have hh := congrArg (fun g : Spec C ⟶ Y ↦ g.appTop a) (show q ≫ i = z ≫ f from hq)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    CommRingCat.comp_apply, show i.appTop a = 0 from ha, map_zero] at hh
  rw [← hh, map_zero]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- A closed complex algebraic subgroup contains the base change of a
smooth integral affine real subgroup if it contains the complexifications
of a nonempty open subset of the real subgroup. -/
theorem baseChangeSubgroup_le_of_open_realPoints
    (G : Grp (Over S)) [IsAffine G.X.left]
    (P : Subobject G) [IsAffine (P : Grp (Over S)).X.left]
    [Smooth (P : Grp (Over S)).X.hom] [IsDomain Γ((P : Grp (Over S)).X.left, ⊤)]
    (Q : Subobject (((Over.pullback b).mapGrp).obj G))
    (hQ : IsClosedSubgroupScheme _ Q)
    {U : Set (pt ⟶ (P : Grp (Over S)).X)}
    (hU : @IsOpen _ (realPointsTopology (P : Grp (Over S)).X.left) U) (hne : U.Nonempty)
    (hfac : ∀ p ∈ U, ∃ q : Spec C ⟶ (Q : Grp (Over (Spec C))).X.left,
      q ≫ Q.arrow.hom.hom.left =
        (pointOfComplexification (P : Grp (Over S)).X
          (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ p)).left ≫
          ((Over.pullback b).map P.arrow.hom.hom).left) :
    baseChangeSubgroup b G P ≤ Q := by
  let F := Over.pullback b
  let H := (P : Grp (Over S))
  let A := F.mapGrp.obj G
  let J := (Q : Grp (Over (Spec C)))
  let f := F.mapGrp.map P.arrow
  let : IsAffineHom G.X.hom := isAffineHom_of_isAffine G.X.hom
  let : IsAffine A.X.left := inferInstanceAs (IsAffine (pullback G.X.hom b))
  let : IsClosedImmersion Q.arrow.hom.hom.left := hQ
  let : IsAffine J.X.left := isAffine_of_isAffineHom Q.arrow.hom.hom.left
  obtain ⟨g, hg⟩ := complexification_factors_of_open_realPoints H Q.arrow.hom.hom.left
    f.hom.hom.left hU hne hfac
  let k : (F.mapGrp.obj H).X ⟶ J.X := Over.homMk g (by
    change g ≫ J.X.hom = (F.mapGrp.obj H).X.hom
    rw [← Q.arrow.hom.hom.w, ← Category.assoc, hg]
    exact f.hom.hom.w)
  have hk : k ≫ Q.arrow.hom.hom = f.hom.hom := Over.OverMorphism.ext hg
  let : Mono Q.arrow.hom.hom := inferInstanceAs (Mono ((Grp.forget (Over (Spec C))).map Q.arrow))
  let : IsMonHom k := {
    one_hom := by
      apply (cancel_mono Q.arrow.hom.hom).mp
      rw [Category.assoc, hk, IsMonHom.one_hom, IsMonHom.one_hom]
    mul_hom := by
      apply (cancel_mono Q.arrow.hom.hom).mp
      rw [Category.assoc, hk, IsMonHom.mul_hom f.hom.hom, Category.assoc,
        IsMonHom.mul_hom Q.arrow.hom.hom, MonoidalCategory.tensorHom_comp_tensorHom_assoc, hk] }
  apply Subobject.le_of_factors
  refine (Subobject.factors_iff _ _).mpr ⟨(baseChangeSubgroupIso b G P).hom ≫ Grp.homMk k, ?_⟩
  have hgrp : Grp.homMk k ≫ Q.arrow = f := Grp.hom_ext _ _ hk
  change (baseChangeSubgroupIso b G P).hom ≫ (Grp.homMk k ≫ Q.arrow) =
    (baseChangeSubgroup b G P).arrow
  rw [hgrp]
  let : Mono P.arrow.hom.hom := inferInstanceAs (Mono ((Grp.forget _).map P.arrow))
  let : Mono (F.map P.arrow.hom.hom) := inferInstance
  let : Mono f := (Grp.forget _).mono_of_mono_map
    (inferInstanceAs (Mono (F.map P.arrow.hom.hom)))
  dsimp only [f, F]
  unfold baseChangeSubgroupIso baseChangeSubgroup
  exact Subobject.underlyingIso_hom_comp_eq_mk _

end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "C" => CommRingCat.of ℂ
local notation "S" => Spec R
local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))
local notation "pt" => specOver ℝ ℝ

private local instance geometricBorelMaximalityAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

private local instance geometricBorelMaximalityOver (H : Grp (Over S)) : H.X.left.Over S := ⟨H.X.hom⟩
private local instance geometricBorelMaximalityGrp (H : Grp (Over S)) :
    GrpObj (H.X.left.asOver S) := H.grp

section OverField
variable {K : Type} [Field K] [IsAlgClosed K]
local notation "S₀" => Spec (CommRingCat.of K)

set_option backward.isDefEq.respectTransparency false in
private theorem solvableSubgroup_mapIso {A : Grp (Over S₀)}
    (e : A ≅ A) (P : Subobject A) (hP : IsSmoothConnectedSolvableSubgroup A P) :
    IsSmoothConnectedSolvableSubgroup A ((Subobject.map e.hom).obj P) := by
  have h : (Subobject.map e.hom).obj P = Subobject.mk (P.arrow ≫ e.hom) := by
    conv_lhs => rw [← Subobject.mk_arrow P]
    exact Subobject.map_mk P.arrow e.hom
  rw [h]
  let Q := Subobject.mk (P.arrow ≫ e.hom)
  let i := Subobject.underlyingIso (P.arrow ≫ e.hom)
  have hi : i.hom ≫ P.arrow ≫ e.hom = Q.arrow :=
    Subobject.underlyingIso_hom_comp_eq_mk _
  have hleft := congrArg (fun f ↦ f.hom.hom.left) hi
  simp only [Grp.comp_hom_hom, Over.comp_left] at hleft
  let : IsIso i.hom.hom.hom.left := inferInstanceAs
    (IsIso (((Grp.forget (Over S₀)) ⋙ Over.forget S₀).map i.hom))
  let : IsIso e.hom.hom.hom.left := inferInstanceAs
    (IsIso (((Grp.forget (Over S₀)) ⋙ Over.forget S₀).map e.hom))
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1.1
  let : Smooth (P : Grp (Over S₀)).X.hom := hP.1.2.1
  let : IsAffineHom (P : Grp (Over S₀)).X.hom := hP.1.2.2.1
  let : LocallyOfFiniteType (P : Grp (Over S₀)).X.hom := hP.1.2.2.2.1
  let : GeometricallyConnected (P : Grp (Over S₀)).X.hom := hP.1.2.2.2.2
  have hclosed : IsClosedSubgroupScheme A Q := by
    change IsClosedImmersion Q.arrow.hom.hom.left
    rw [← hleft]
    infer_instance
  have hsm : Smooth (Q : Grp (Over S₀)).X.hom := by
    rw [← i.hom.hom.hom.w]
    infer_instance
  have haff : IsAffineHom (Q : Grp (Over S₀)).X.hom := by
    rw [← i.hom.hom.hom.w]
    infer_instance
  have hft : LocallyOfFiniteType (Q : Grp (Over S₀)).X.hom := by
    rw [← i.hom.hom.hom.w]
    infer_instance
  have hconn : GeometricallyConnected (Q : Grp (Over S₀)).X.hom := by
    rw [← i.hom.hom.hom.w, MorphismProperty.cancel_left_of_respectsIso
      (P := @GeometricallyConnected) i.hom.hom.hom.left]
    infer_instance
  let p := ((yonedaGrp.mapIso i).app (op (specOver K K))).groupIsoToMulEquiv
  have hsolv : Group.IsSolvable (specOver K K ⟶ (Q : Grp (Over S₀)).X) :=
    @Group.isSolvable_of_surjective _ _ _ _ p.symm.toMonoidHom p.symm.surjective hP.2
  exact ⟨⟨hclosed, hsm, haff, hft, hconn⟩, hsolv⟩

end OverField

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- If an open set of the real points of the prescribed geometric Borel
lies in a complex conjugate of a smooth geometrically connected real
subgroup with solvable complex points, the two complex subgroups coincide. -/
theorem geometricBorel_complexification_eq_of_open_realPoints
    (G : Grp (Over S)) [IsAffine G.X.left]
    (B P : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (hP : IsClosedSubgroupScheme G P)
    [IsAffine (P : Grp (Over S)).X.left] [Smooth (P : Grp (Over S)).X.hom]
    [GeometricallyConnected (P : Grp (Over S)).X.hom]
    (hsolv : Group.IsSolvable (specOver ℝ ℂ ⟶ (P : Grp (Over S)).X))
    (e : ((Over.pullback b).mapGrp.obj G) ≅ ((Over.pullback b).mapGrp.obj G))
    {U : Set (pt ⟶ (B : Grp (Over S)).X)}
    (hU : @IsOpen _ (realPointsTopology (B : Grp (Over S)).X.left) U) (hne : U.Nonempty) :
    let Q := (Subobject.map e.hom).obj (baseChangeSubgroup b G P)
    (∀ p ∈ U, ∃ q : Spec C ⟶ (Q : Grp (Over (Spec C))).X.left,
      q ≫ Q.arrow.hom.hom.left =
        (pointOfComplexification (B : Grp (Over S)).X
          (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ p)).left ≫
          ((Over.pullback b).map B.arrow.hom.hom).left) →
    baseChangeSubgroup b G B = Q := by
  intro Q hfac
  let H := (B : Grp (Over S))
  let : IsClosedImmersion B.arrow.hom.hom.left := isClosedSubgroupScheme_of_geometricBorel G B hB
  let : IsAffine H.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
  let : Smooth H.X.hom := (smooth_geometricallyConnected_of_geometricBorel G B hB).1
  let : Smooth (H.X.left ↘ S) := inferInstanceAs (Smooth H.X.hom)
  let : GeometricallyConnected (H.X.left ↘ S) :=
    (smooth_geometricallyConnected_of_geometricBorel G B hB).2
  let A := (Γ(H.X.left, ⊤) : Type)
  let : Algebra ℝ A := AlgHomPointsPresheaf.gammaAlgebra R (H.X.left.asOver S)
  let : IsDomain (ℂ ⊗[ℝ] A) := isDomain_complexification_of_geometricallyConnected H.X.left
  let : IsDomain Γ(H.X.left, ⊤) := Function.Injective.isDomain
    (Algebra.TensorProduct.includeRight : A →ₐ[ℝ] ℂ ⊗[ℝ] A)
    (Algebra.TensorProduct.includeRight_injective Complex.ofReal_injective)
  have hQ : IsSmoothConnectedSolvableSubgroup ((Over.pullback b).mapGrp.obj G) Q :=
    solvableSubgroup_mapIso e _ (isSmoothConnectedSolvableSubgroup_complexification G P hP hsolv)
  have hle := baseChangeSubgroup_le_of_open_realPoints G B Q hQ.1.1 hU hne hfac
  exact le_antisymm hle (hB.2.2 hQ hle)

end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "C" => CommRingCat.of ℂ
local notation "S" => Spec R
local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicitySmooth originalRealLieSimplicityTopology originalRealLieSimplicityCharts
  originalRealLieSimplicityLieGroup originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityFinite

private abbrev realSubgroupHom {G H : Grp (Over S)} (i : H ⟶ G) :
    (pt ⟶ H.X) →* (pt ⟶ G.X) := ((yonedaGrp.map i).app (op pt)).hom

set_option backward.isDefEq.respectTransparency false in
/-- An ambient algebraic conjugacy between two complexified subgroups
identifies the dimensions of their original real tangent spaces. -/
theorem realPointsDimension_eq_of_baseChangeSubgroup_mapIso
    (G : Grp (Over S)) (B P : Subobject G)
    [IsAffine (B : Grp (Over S)).X.left] [Smooth (B : Grp (Over S)).X.hom]
    [IsAffine (P : Grp (Over S)).X.left] [Smooth (P : Grp (Over S)).X.hom]
    (e : ((Over.pullback b).mapGrp.obj G) ≅ ((Over.pullback b).mapGrp.obj G))
    (h : baseChangeSubgroup b G B = (Subobject.map e.hom).obj (baseChangeSubgroup b G P)) :
    realPointsDimension (B : Grp (Over S)).X.left = realPointsDimension (P : Grp (Over S)).X.left := by
  let B' := baseChangeSubgroup b G B
  let P' := baseChangeSubgroup b G P
  have hm : (Subobject.map e.hom).obj P' = Subobject.mk (P'.arrow ≫ e.hom) := by
    conv_lhs => rw [← Subobject.mk_arrow P']
    exact Subobject.map_mk P'.arrow e.hom
  let f : (B' : Grp (Over (Spec C))) ≅ (P' : Grp (Over (Spec C))) :=
    eqToIso (congrArg Subobject.underlying.obj (h.trans hm)) ≪≫
      Subobject.underlyingIso (P'.arrow ≫ e.hom)
  exact realPointsDimension_eq_of_complexification_iso _ _
    ((baseChangeSubgroupIso b G B).symm ≪≫ f ≪≫ baseChangeSubgroupIso b G P)

set_option backward.isDefEq.respectTransparency false in
private theorem finrank_range_homLieHom_of_closedImmersion
    {G H : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine H.X.left] [Smooth H.X.hom]
    (j : H ⟶ G) [IsClosedImmersion j.hom.hom.left]
    (hj : ContMDiff (Chart H) (Chart G) ∞ (realSubgroupHom j)) :
    Module.finrank ℝ (LieGroups.homLieHom (realSubgroupHom j) hj).range =
      realPointsDimension H.X.left := by
  let f := j.hom.hom.left
  let : f.IsOver S := ⟨j.hom.hom.w⟩
  let : IsMonHom (f.asOver S) := inferInstanceAs (IsMonHom j.hom.hom)
  have hd := (realPointsMap_smoothClosedEmbedding H.X.left f).2.2
  have hi : Function.Injective
      (LieGroups.homLieHom (realSubgroupHom j) hj) := hd 1
  change Module.finrank ℝ
      (LieGroups.homLieHom (realSubgroupHom j) hj).toLinearMap.range =
    realPointsDimension H.X.left
  rw [LinearMap.finrank_range_of_inj hi]
  change Module.finrank ℝ (Model H) = realPointsDimension H.X.left
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- If the two original smooth closed subgroups have the same real tangent
dimension, inclusion of the complexified differential images up to an
ambient automorphism is equality. -/
theorem complexified_range_eq_of_le_of_eq_realPointsDimension
    {G H J : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine H.X.left] [Smooth H.X.hom] [IsAffine J.X.left] [Smooth J.X.hom]
    (i : H ⟶ G) (j : J ⟶ G) [IsClosedImmersion i.hom.hom.left] [IsClosedImmersion j.hom.hom.left]
    (hi : ContMDiff (Chart H) (Chart G) ∞ (realSubgroupHom i))
    (hj : ContMDiff (Chart J) (Chart G) ∞ (realSubgroupHom j))
    (d : (ℂ ⊗[ℝ] Tangent G) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] Tangent G))
    (hd : realPointsDimension H.X.left = realPointsDimension J.X.left) :
    let U := (complexifiedLieSubalgebra
      (LieGroups.homLieHom (realSubgroupHom i) hi).range).toSubmodule
    let V := (complexifiedLieSubalgebra
      (LieGroups.homLieHom (realSubgroupHom j) hj).range).toSubmodule
    U ≤ V.map d.toLinearMap → U = V.map d.toLinearMap := by
  intro U V h
  apply Submodule.eq_of_le_of_finrank_le h
  have hdim : Module.finrank ℂ (V.map d.toLinearMap) = Module.finrank ℂ V :=
    LinearEquiv.finrank_map_eq d.toLinearEquiv V
  rw [hdim]
  change Module.finrank ℂ (complexifiedLieSubalgebra
      (LieGroups.homLieHom (realSubgroupHom j) hj).range) ≤
    Module.finrank ℂ (complexifiedLieSubalgebra
      (LieGroups.homLieHom (realSubgroupHom i) hi).range)
  rw [finrank_complexifiedLieSubalgebra, finrank_complexifiedLieSubalgebra,
    finrank_range_homLieHom_of_closedImmersion j hj, finrank_range_homLieHom_of_closedImmersion i hi, hd]

end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite LieAlgebra
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups TauCeti
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local notation "S" => Spec (CommRingCat.of ℝ)
local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "pt" => specOver ℝ ℝ
local notation "ct" => specOver ℝ ℂ
local notation "β" => Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)
local notation "Mat" n:arg => Matrix (Fin n) (Fin n) ℝ
local notation "CMat" n:arg => Matrix (Fin n) (Fin n) ℂ

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicitySmooth originalRealLieSimplicityTopology originalRealLieSimplicityCharts
  originalRealLieSimplicityLieGroup originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityFinite originalRealLieSimplicityAlgClosure

private local instance (n : ℕ) : CompleteSpace (Mat n) := FiniteDimensional.complete ℝ _

private abbrev subgroupRealHom {G H : Grp (Over S)} (f : H ⟶ G) :
    (pt ⟶ H.X) →* (pt ⟶ G.X) := ((yonedaGrp.map f).app (op pt)).hom

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- Geometric maximality turns compact conjugate inclusion of the
complexified Borel Lie algebras into equality. -/
theorem complexified_geometricBorel_eq_of_matrixLie_inclusion
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    (B P : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (hP : IsClosedSubgroupScheme G P)
    [IsAffine (P : Grp (Over S)).X.left] [Smooth (P : Grp (Over S)).X.hom]
    [GeometricallyConnected (P : Grp (Over S)).X.hom]
    (hsolv : Group.IsSolvable (ct ⟶ (P : Grp (Over S)).X))
    {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion f.hom.hom.left]
    (hf : ContMDiff (Chart G) 𝓘(ℝ, Mat n) ∞ (subgroupRealMatrixHom f))
    (z : ct ⟶ G.X) (e : (ℂ ⊗[ℝ] Tangent G) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] Tangent G)) :
    letI : IsClosedImmersion B.arrow.hom.hom.left := isClosedSubgroupScheme_of_geometricBorel G B hB
    letI : IsAffine (B : Grp (Over S)).X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
    letI : Smooth (B : Grp (Over S)).X.hom := (smooth_geometricallyConnected_of_geometricBorel G B hB).1
    ∀ (hi : ContMDiff (Chart (B : Grp (Over S))) (Chart G) ∞ (subgroupRealHom B.arrow))
      (hj : ContMDiff (Chart (P : Grp (Over S))) (Chart G) ∞ (subgroupRealHom P.arrow)),
    let d := (LieGroups.unitsLieAlgebraEquiv (A := Mat n)).toLieHom.comp
      (LieGroups.homLieHom (subgroupRealMatrixHom f) hf)
    let E := complexifiedLieMatrix d
    let R := generalLinearPointHom G.X.left n ℂ f
    let b := complexifiedLieSubalgebra (LieGroups.homLieHom (subgroupRealHom B.arrow) hi).range
    let p := complexifiedLieSubalgebra (LieGroups.homLieHom (subgroupRealHom P.arrow) hj).range
    (∀ X, E (e X) = (R z⁻¹ : CMat n) * E X * (R z : CMat n)) →
    b.map e.toLieHom ≤ p →
    b.toSubmodule = p.toSubmodule.map e.symm.toLinearMap := by
  let H := (B : Grp (Over S))
  let J := (P : Grp (Over S))
  let : IsClosedImmersion B.arrow.hom.hom.left := isClosedSubgroupScheme_of_geometricBorel G B hB
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsAffine H.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
  let : Smooth H.X.hom := (smooth_geometricallyConnected_of_geometricBorel G B hB).1
  intro hi hj d E R b p hmat hinc
  let F := Over.pullback β
  let eZ := conjugationIsoOfComplexPoint G z
  let Q := (Subobject.map eZ.hom).obj (baseChangeSubgroup β G P)
  let a := F.mapGrp.map P.arrow ≫ eZ.hom
  let : Mono P.arrow.hom.hom := inferInstanceAs (Mono ((Grp.forget _).map P.arrow))
  let : Mono (F.map P.arrow.hom.hom) := inferInstance
  let : Mono (F.mapGrp.map P.arrow) := (Grp.forget _).mono_of_mono_map
    (inferInstanceAs (Mono (F.map P.arrow.hom.hom)))
  let : Mono a := inferInstanceAs (Mono (F.mapGrp.map P.arrow ≫ eZ.hom))
  have hQ : Q = Subobject.mk a := by
    change (Subobject.map eZ.hom).obj (baseChangeSubgroup β G P) = _
    unfold baseChangeSubgroup
    exact Subobject.map_mk (F.mapGrp.map P.arrow) eZ.hom
  obtain ⟨Φ, hzero, hone, hΦ⟩ := exists_lieGroupExp_localHomeomorph (I := Chart H) (G := pt ⟶ H.X)
  have hne : Φ.target.Nonempty := ⟨Φ 0, Φ.map_source hzero⟩
  have hfac (g : pt ⟶ H.X) (hg : g ∈ Φ.target) :
      ∃ q : Spec (CommRingCat.of ℂ) ⟶ (Q : Grp (Over SC)).X.left,
        q ≫ Q.arrow.hom.hom.left =
          (pointOfComplexification H.X (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ g)).left ≫
            (F.map B.arrow.hom.hom).left := by
    let X := Φ.symm g
    have hgexp : lieGroupExp (I := Chart H) X = g :=
      (hΦ (Φ.map_target hg)).trans (Φ.right_inv hg)
    obtain ⟨w, hw⟩ := complex_point_conjugate_exponential_mem_of_borelLie_le
      B.arrow P.arrow hi hj f hf z e hmat hinc X
    let y := specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ g ≫ B.arrow.hom.hom
    have hw' : w ≫ P.arrow.hom.hom = z⁻¹ * y * z := by
      change _ = z⁻¹ * (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫
        (g ≫ B.arrow.hom.hom)) * z
      rw [← hgexp]
      exact hw
    have hya : complexPointMulEquiv J w ≫ a.hom.hom = complexPointMulEquiv G y := by
      change complexPointMulEquiv J w ≫ ((F.mapGrp.map P.arrow) ≫ eZ.hom).hom.hom = _
      rw [Grp.comp_hom_hom, ← Category.assoc]
      have hm : complexPointMulEquiv J w ≫ (F.map P.arrow.hom.hom) =
          complexPointMulEquiv G (w ≫ P.arrow.hom.hom) := by
        simp only [complexPointMulEquiv_apply]
        exact complexPointEquiv_natural P.arrow.hom.hom w
      change (complexPointMulEquiv J w ≫ F.map P.arrow.hom.hom) ≫ eZ.hom.hom.hom = _
      rw [hm, complexPointMulEquiv_comp_conjugationIsoOfComplexPoint, hw']
      congr 1
      group
    rw [hQ]
    let s := (Subobject.underlyingIso a).inv
    let q := complexPointMulEquiv J w ≫ s.hom.hom
    refine ⟨q.left, ?_⟩
    have hs : s ≫ (Subobject.mk a).arrow = a := Subobject.underlyingIso_arrow a
    have hq : q ≫ (Subobject.mk a).arrow.hom.hom = complexPointMulEquiv G y := by
      change complexPointMulEquiv J w ≫ s.hom.hom ≫ (Subobject.mk a).arrow.hom.hom = _
      rw [← Grp.comp_hom_hom, hs]
      exact hya
    have h := congrArg Over.Hom.left hq
    rw [Over.comp_left, complexPointMulEquiv_left_eq_pointOfComplexification] at h
    rw [h, show y = (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ g) ≫ B.arrow.hom.hom by
      exact (Category.assoc _ _ _).symm, ← pointOfComplexification_natural, Over.comp_left]
  have hscheme : baseChangeSubgroup β G B = Q :=
    geometricBorel_complexification_eq_of_open_realPoints G B P hB hP hsolv eZ Φ.open_target hne hfac
  have hdim := realPointsDimension_eq_of_baseChangeSubgroup_mapIso G B P eZ hscheme
  apply complexified_range_eq_of_le_of_eq_realPointsDimension B.arrow P.arrow hi hj e.symm hdim
  intro X hX
  exact ⟨e X, hinc ⟨X, hX, rfl⟩, e.symm_apply_apply X⟩


end Langlands.RealCoveringGroups

end
end

