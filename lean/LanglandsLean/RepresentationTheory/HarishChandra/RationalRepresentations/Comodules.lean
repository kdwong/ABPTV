import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RationalRestriction
import Mathlib.RepresentationTheory.Rep.Basic

/-! # Right comodules and rational modules as equivalent categories -/

noncomputable section

open Langlands.RealCoveringGroups Langlands.AlgebraicGeometry CategoryTheory

namespace Langlands.HarishChandra

universe u

variable {K : Type*} [Group K] (G : ComplexAffineGroup K)

/-- A vector space with a right coaction of the coordinate Hopf algebra. -/
structure RightComodule where
  V : ModuleCat.{u} ℂ
  coaction : Comodule ℂ G.Coord V

instance : Category (RightComodule.{u} G) where
  Hom X Y := Comodule.Hom X.coaction Y.coaction
  id X := (G.comoduleHomEquiv X.coaction X.coaction).symm (.id _)
  comp {X Y Z} f g := (G.comoduleHomEquiv X.coaction Z.coaction).symm
    (((G.comoduleHomEquiv Y.coaction Z.coaction) g).comp
      ((G.comoduleHomEquiv X.coaction Y.coaction) f))
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The full subcategory of rational actions. -/
def rational : ObjectProperty (Rep.{u} ℂ K) := fun X ↦ G.IsRational X.ρ

/-- Evaluation of coactions at complex points, acting identically on linear maps. -/
def evaluation : RightComodule.{u} G ⥤ (rational.{u} G).FullSubcategory where
  obj X := ⟨Rep.of (G.rationalAction X.coaction).val, (G.rationalAction X.coaction).property⟩
  map {X Y} f := ObjectProperty.homMk (Rep.ofHom (G.comoduleHomEquiv X.coaction Y.coaction f))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The coaction associated to a rational module. -/
def coactionOf (X : (rational.{u} G).FullSubcategory) : RightComodule.{u} G :=
  ⟨ModuleCat.of ℂ X.obj, (G.comoduleEquivRational X.obj).symm ⟨X.obj.ρ, X.property⟩⟩

theorem evaluation_coactionOf (X : (rational.{u} G).FullSubcategory) :
    (evaluation G).obj (coactionOf G X) = X := by
  apply ObjectProperty.FullSubcategory.ext
  exact congrArg Rep.of (congrArg Subtype.val
    ((G.comoduleEquivRational X.obj).apply_symm_apply ⟨X.obj.ρ, X.property⟩))

instance : (evaluation.{u} G).IsEquivalence where
  faithful := ⟨fun {X Y} _ _ h ↦ (G.comoduleHomEquiv X.coaction Y.coaction).injective
    (congrArg (fun f ↦ f.hom.hom) h)⟩
  full := ⟨fun {X Y} f ↦ ⟨(G.comoduleHomEquiv X.coaction Y.coaction).symm f.hom.hom, rfl⟩⟩
  essSurj := CategoryTheory.Functor.essSurj_of_surj fun X ↦
    ⟨coactionOf G X, evaluation_coactionOf G X⟩

/-- The equivalence of categories in arbitrary dimension.

Blueprint: harish_chandra.rational_comodules
-/
def comoduleEquivalence : RightComodule.{u} G ≌ (rational.{u} G).FullSubcategory :=
  (evaluation G).asEquivalence

end Langlands.HarishChandra
