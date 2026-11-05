import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Closed and normal subgroup schemes

The ambient group scheme is an existing Mathlib `Grp (Over S)` object, and
subgroup schemes are its existing `Subobject`s. For the project's usual
typeclass-on-schemes convention, the ambient object is precisely
`Grp.mk (Scheme.asOver G S)`. No group-scheme wrapper is introduced.

## Knowledge base

The home node is `affine_group_schemes.closed_normal_subgroups`, in
`AlgebraicGroups.AffineGroupSchemes`. Closedness is the actual scheme
closed-immersion predicate. Normality is required on every test-scheme
point group. Neither notion refers only to points over the ground field.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite
open CategoryTheory.Limits
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.AlgebraicGeometry

variable {S : Scheme.{u}} (A : Grp (Over S))

/-- The point subgroup is the image of the actual inclusion on the given
test-scheme point group.

Blueprint: affine_group_schemes.closed_normal_subgroups
-/
def subgroupSchemePoints (P : Subobject A) (T : Over S) : Subgroup (T ⟶ A.X) :=
  (((yonedaGrp.map P.arrow).app (op T)).hom).range

/-- A subgroup scheme is closed when its underlying inclusion of schemes
is a closed immersion.

Blueprint: affine_group_schemes.closed_normal_subgroups
-/
def IsClosedSubgroupScheme (P : Subobject A) : Prop :=
  IsClosedImmersion P.arrow.hom.hom.left

/-- A subgroup scheme is normal when its image is normal on every
test-scheme point group.

Blueprint: affine_group_schemes.closed_normal_subgroups
-/
def IsNormalSubgroupScheme (P : Subobject A) : Prop :=
  ∀ T : Over S, (subgroupSchemePoints A P T).Normal

/-- Point-subgroup membership is literal factorization through the inclusion.

Blueprint: affine_group_schemes.closed_normal_subgroups
-/
theorem mem_subgroupSchemePoints_iff (P : Subobject A) (T : Over S) (x : T ⟶ A.X) :
    x ∈ subgroupSchemePoints A P T ↔
      ∃ p : T ⟶ (P : Grp (Over S)).X, p ≫ P.arrow.hom.hom = x := Iff.rfl

/-- The inclusion of a subgroup scheme induces an injection on every
test-scheme point group.

Blueprint: affine_group_schemes.closed_normal_subgroups
-/
theorem subgroupSchemePoints_injective (P : Subobject A) (T : Over S) :
    Function.Injective (((yonedaGrp.map P.arrow).app (op T)).hom) := by
  have : Mono P.arrow.hom.hom :=
    inferInstanceAs (Mono ((Grp.forget (Over S)).map P.arrow))
  intro x y h
  apply (cancel_mono P.arrow.hom.hom).mp
  exact h

/-- Inclusion of subgroup schemes implies inclusion on every point group.

Blueprint: affine_group_schemes.closed_normal_subgroups
-/
theorem subgroupSchemePoints_mono {P Q : Subobject A} (h : P ≤ Q) (T : Over S) :
    subgroupSchemePoints A P T ≤ subgroupSchemePoints A Q T := by
  intro x hx
  obtain ⟨p, rfl⟩ := (mem_subgroupSchemePoints_iff A P T x).mp hx
  apply (mem_subgroupSchemePoints_iff A Q T _).mpr
  refine ⟨p ≫ (Subobject.ofLE P Q h).hom.hom, ?_⟩
  have heq := congrArg (fun f : (P : Grp (Over S)) ⟶ A ↦ f.hom.hom)
    (Subobject.ofLE_arrow h)
  simpa only [Grp.comp_hom_hom, Category.assoc] using congrArg (fun f ↦ p ≫ f) heq

/-- The whole subgroup scheme has the whole test-scheme point subgroup.

Blueprint: affine_group_schemes.closed_normal_subgroups
-/
theorem subgroupSchemePoints_top (T : Over S) :
    subgroupSchemePoints A ⊤ T = ⊤ := by
  apply MonoidHom.range_eq_top.mpr
  exact (ConcreteCategory.bijective_of_isIso
    ((yonedaGrp.map (⊤ : Subobject A).arrow).app (op T))).surjective

/-- The trivial subgroup scheme has the trivial test-scheme point subgroup.

Blueprint: affine_group_schemes.closed_normal_subgroups
-/
theorem subgroupSchemePoints_bot (T : Over S) :
    subgroupSchemePoints A ⊥ T = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  change x = 1
  obtain ⟨p, rfl⟩ := (mem_subgroupSchemePoints_iff A ⊥ T x).mp hx
  rw [Subobject.bot_arrow]
  change p ≫ (CartesianMonoidalCategory.toUnit _ ≫ MonObj.one) =
    CartesianMonoidalCategory.toUnit _ ≫ MonObj.one
  rw [← Category.assoc]
  congr 1
  exact CartesianMonoidalCategory.toUnit_unique _ _

/-- The whole subgroup scheme is closed.

Blueprint: affine_group_schemes.closed_normal_subgroups
-/
theorem isClosedSubgroupScheme_top : IsClosedSubgroupScheme A ⊤ := by
  unfold IsClosedSubgroupScheme
  have : IsIso (⊤ : Subobject A).arrow.hom.hom := by infer_instance
  change IsClosedImmersion ((Over.forget S).map (⊤ : Subobject A).arrow.hom.hom)
  infer_instance

/-- The whole subgroup scheme is normal on every test-scheme point group.

Blueprint: affine_group_schemes.closed_normal_subgroups
-/
theorem isNormalSubgroupScheme_top : IsNormalSubgroupScheme A ⊤ := by
  intro T
  rw [subgroupSchemePoints_top]
  infer_instance

/-- The trivial subgroup scheme is normal on every test-scheme point group.

Blueprint: affine_group_schemes.closed_normal_subgroups
-/
theorem isNormalSubgroupScheme_bot : IsNormalSubgroupScheme A ⊥ := by
  intro T
  rw [subgroupSchemePoints_bot]
  infer_instance

private theorem baseChange_preservesMonomorphisms {T : Scheme.{u}} (f : T ⟶ S) :
    Functor.PreservesMonomorphisms ((Over.pullback f).mapGrp) := by
  have : PreservesLimitsOfShape WalkingCospan
      ((Over.pullback f).mapGrp ⋙ Grp.forget (Over T)) := by
    change PreservesLimitsOfShape WalkingCospan
      (Grp.forget (Over S) ⋙ Over.pullback f)
    infer_instance
  have : PreservesLimitsOfShape WalkingCospan ((Over.pullback f).mapGrp) :=
    preservesLimitsOfShape_of_reflects_of_preserves
      ((Over.pullback f).mapGrp) (Grp.forget (Over T))
  infer_instance

/-- Base change of a subgroup is the subobject represented by the image of
its inclusion under the existing pullback functor on group objects.

Blueprint: affine_group_schemes.closed_normal_subgroups
-/
def baseChangeSubgroup {T : Scheme.{u}} (f : T ⟶ S) (A : Grp (Over S)) (P : Subobject A) :
    Subobject (((Over.pullback f).mapGrp).obj A) := by
  have := baseChange_preservesMonomorphisms f
  exact Subobject.mk (((Over.pullback f).mapGrp).map P.arrow)

/-- The base-changed subobject has the canonical isomorphism to the actual
pullback of its original subgroup object.

Blueprint: affine_group_schemes.closed_normal_subgroups
-/
def baseChangeSubgroupIso {T : Scheme.{u}} (f : T ⟶ S) (A : Grp (Over S))
    (P : Subobject A) :
    (baseChangeSubgroup f A P : Grp (Over T)) ≅
      ((Over.pullback f).mapGrp).obj (P : Grp (Over S)) := by
  have := baseChange_preservesMonomorphisms f
  exact Subobject.underlyingIso (((Over.pullback f).mapGrp).map P.arrow)

set_option backward.isDefEq.respectTransparency false in
/-- Points of the existing equalizer subgroup are precisely the points on which
the two original homomorphisms agree.

Blueprint: affine_group_schemes.closed_normal_subgroups
-/
theorem mem_subgroupSchemePoints_equalizer_iff {B : Grp (Over S)}
    (f g : A ⟶ B) (T : Over S) (p : T ⟶ A.X) :
    p ∈ subgroupSchemePoints A (equalizerSubobject f g) T ↔
      p ≫ f.hom.hom = p ≫ g.hom.hom := by
  rw [mem_subgroupSchemePoints_iff]
  constructor
  · rintro ⟨q, rfl⟩
    have h := congrArg (fun k ↦ k.hom.hom) (equalizerSubobject_arrow_comp f g)
    simpa only [Grp.comp_hom_hom, Category.assoc] using
      congrArg (fun k ↦ q ≫ k) h
  · intro hp
    let F := Grp.forget (Over S)
    let hF := isLimitOfHasEqualizerOfPreservesLimit F f g
    let q := hF.lift (Fork.ofι p hp)
    refine ⟨q ≫ (equalizerSubobjectIso f g).inv.hom.hom, ?_⟩
    have h := congrArg (fun k ↦ k.hom.hom) (equalizerSubobject_arrow' f g)
    simp only [Grp.comp_hom_hom] at h
    rw [Category.assoc, h]
    exact Fork.IsLimit.lift_ι hF

set_option backward.isDefEq.respectTransparency false in
/-- An equalizer subgroup is closed when the target group scheme is separated
over the base.

Blueprint: affine_group_schemes.closed_normal_subgroups
-/
theorem isClosedSubgroupScheme_equalizer {B : Grp (Over S)} [IsSeparated B.X.hom]
    (f g : A ⟶ B) : IsClosedSubgroupScheme A (equalizerSubobject f g) := by
  let F := Grp.forget (Over S)
  have hi : IsClosedImmersion (equalizer.ι f g).hom.hom.left := by
    have : IsSeparated (F.obj B).hom := inferInstanceAs (IsSeparated B.X.hom)
    have : IsIso (equalizerComparison f g F).left := by
      change IsIso ((Over.forget S).map (equalizerComparison f g F))
      infer_instance
    have : IsClosedImmersion (equalizer.ι (F.map f) (F.map g)).left :=
      isClosedImmersion_equalizer_ι_left (F.map f) (F.map g)
    have h := congrArg (fun k ↦ k.left) (equalizerComparison_comp_π f g F)
    change (equalizerComparison f g F).left ≫
      (equalizer.ι (F.map f) (F.map g)).left = (equalizer.ι f g).hom.hom.left at h
    rw [← h]
    infer_instance
  have h := congrArg (fun k ↦ k.hom.hom.left) (equalizerSubobject_arrow f g)
  simp only [Grp.comp_hom_hom, Over.comp_left] at h
  have : IsIso (equalizerSubobjectIso f g).hom.hom.hom.left := by
    change IsIso (((Grp.forget (Over S)) ⋙ Over.forget S).map
      (equalizerSubobjectIso f g).hom)
    infer_instance
  unfold IsClosedSubgroupScheme
  rw [← h]
  infer_instance

end Langlands.AlgebraicGeometry
