import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Relations
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.RepresentationTheory.Rep.Basic

/-! # The abelian category of algebraic modules for a Harish-Chandra pair

The two actions determine a representation of the free monoid on the
disjoint union of the group and the Lie algebra. The full subcategory cut
out by the relations is closed under subobjects, quotients and small
colimits. In particular its direct sums are the ordinary algebraic direct
sums, with the actions on each summand.
-/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  (P : HarishChandraPair K g)

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u

/-- Representations of the words arising from algebraic pair modules. -/
def algebraic : ObjectProperty (Rep.{u} ℂ (FreeMonoid (K ⊕ g))) := fun V ↦
  ∃ (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V),
    IsGKModule P ρ σ ∧ V.ρ = joint ρ σ

/-- The category of all algebraic modules for the pair, without finiteness
of multiplicities or finite generation.

Blueprint: harish_chandra.pair_category
-/
abbrev GK := (algebraic.{u} P).FullSubcategory

variable {P}

/-- Regard specified compatible actions as an object of the category. -/
def ofActions {V : Type u} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
    {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V} (h : IsGKModule P ρ σ) : GK.{u} P :=
  ⟨Rep.of (joint ρ σ), ρ, σ, h, rfl⟩

/-- Categorical morphisms are precisely the simultaneous intertwiners.

Blueprint: harish_chandra.pair_category
-/
def homEquiv {V W : Type u} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
    {τ : Representation ℂ K W} {δ : g →ₗ⁅ℂ⁆ Module.End ℂ W}
    (h : IsGKModule P ρ σ) (h' : IsGKModule P τ δ) :
    (ofActions h ⟶ ofActions h') ≃ Hom ρ σ τ δ where
  toFun f := f.hom.hom
  invFun f := ObjectProperty.homMk (Rep.ofHom f)
  left_inv _ := rfl
  right_inv _ := rfl

variable (P)

instance : (algebraic.{u} P).IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ h := by
    have hi := (Rep.mono_iff_injective f).mp inferInstance
    obtain ⟨p, hp⟩ := f.hom.toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr hi)
    apply (exists_joint_iff P X.ρ).mpr
    intro x
    apply ((exists_joint_iff P Y.ρ).mp h (f.hom x)).map p
    intro m
    rw [← Rep.hom_comm_apply]
    exact LinearMap.congr_fun hp _

instance : (algebraic.{u} P).IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ h := by
    apply (exists_joint_iff P Y.ρ).mpr
    intro y
    obtain ⟨x, rfl⟩ := (Rep.epi_iff_surjective f).mp inferInstance y
    exact ((exists_joint_iff P X.ρ).mp h x).map f.hom.toLinearMap _ (fun m ↦ Rep.hom_comm_apply f m x)

instance : (algebraic.{u} P).ContainsZero where
  exists_zero := by
    refine ⟨0, isZero_zero _, (exists_joint_iff P _).mpr fun x ↦ ?_⟩
    have := (Rep.isZero_iff ℂ _ (0 : (Rep.{u} ℂ (FreeMonoid (K ⊕ g))))).mp (isZero_zero _)
    rw [Subsingleton.elim x 0]
    exact (relationSpace P _).zero_mem

/-- The relations hold on every small colimit. A map annihilating all
images of the structure maps is zero by the universal property. -/
instance (J : Type u) [Category.{u} J] :
    (algebraic.{u} P).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨D⟩
    let S := relationSpace P X.ρ
    let F := forget₂ (Rep.{u} ℂ (FreeMonoid (K ⊕ g))) (ModuleCat.{u} ℂ)
    have h := isColimitOfPreserves F D.isColimit
    have e : ModuleCat.ofHom S.mkQ = 0 := by
      apply h.hom_ext
      intro j
      rw [comp_zero]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      apply (Submodule.Quotient.mk_eq_zero S).mpr
      let f := D.ι.app j
      exact ((exists_joint_iff P _).mp (D.prop_diag_obj j) v).map f.hom.toLinearMap _
        (fun m ↦ Rep.hom_comm_apply f m v)
    apply (exists_joint_iff P _).mpr
    intro v
    exact (Submodule.Quotient.mk_eq_zero S).mp (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp e) v)

instance : (algebraic.{u} P).IsClosedUnderFiniteProducts := by
  apply ObjectProperty.IsClosedUnderFiniteProducts.of_isClosedUnderLimitsOfShape.{u}
  intro J _
  constructor
  rintro X ⟨D⟩
  let f : J → (Rep.{u} ℂ (FreeMonoid (K ⊕ g))) := D.diag.obj ∘ Discrete.mk
  have := HasBiproduct.of_hasProduct f
  let e : ∏ᶜ f ≅ X := (HasLimit.isoOfNatIso (Discrete.natIsoFunctor (F := D.diag))).symm ≪≫
    limit.isoLimitCone ⟨_, D.isLimit⟩
  exact (algebraic.{u} P).prop_of_iso ((biproduct.isoCoproduct f).symm ≪≫
    biproduct.isoProduct f ≪≫ e)
      ((algebraic.{u} P).prop_colimit (Discrete.functor f) (fun j ↦ D.prop_diag_obj j))

/-- Kernels and cokernels are inherited from representations, so the
category of algebraic pair modules is abelian. -/
instance : Abelian (GK.{u} P) := inferInstanceAs (Abelian (algebraic.{u} P).FullSubcategory)

/-- Small direct sums exist in the algebraic category. -/
instance : HasCoproducts.{u} (GK.{u} P) := fun _ ↦ inferInstance

end Langlands.HarishChandra




