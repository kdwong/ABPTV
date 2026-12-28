import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Subquotient
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Preadditive.LeftExact

/-! # Kernels, cokernels and exactness on the underlying vector spaces -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  (P : HarishChandraPair K g)

open CategoryTheory CategoryTheory.Limits

universe u

instance : PreservesFiniteLimits (algebraic.{u} P).ι :=
  have := (algebraic.{u} P).preservesKernels_ι
  CategoryTheory.Functor.preservesFiniteLimits_of_preservesKernels _

instance : PreservesFiniteColimits (algebraic.{u} P).ι :=
  have := (algebraic.{u} P).preservesCokernels_ι
  CategoryTheory.Functor.preservesFiniteColimits_of_preservesCokernels _

namespace GK

/-- The faithful exact functor to complex vector spaces. -/
abbrev underlying : GK.{u} P ⥤ ModuleCat.{u} ℂ :=
  (algebraic.{u} P).ι ⋙ forget₂ (Rep.{u} ℂ (FreeMonoid (K ⊕ g))) (ModuleCat.{u} ℂ)

instance : PreservesFiniteLimits (underlying.{u} P) :=
  comp_preservesFiniteLimits (algebraic.{u} P).ι (forget₂ _ (ModuleCat.{u} ℂ))

instance : PreservesFiniteColimits (underlying.{u} P) :=
  comp_preservesFiniteColimits (algebraic.{u} P).ι (forget₂ _ (ModuleCat.{u} ℂ))

variable {P} {X Y : GK.{u} P}

theorem injective (f : X ⟶ Y) [Mono f] : Function.Injective f.hom.hom :=
  (ModuleCat.mono_iff_injective ((underlying P).map f)).mp inferInstance

theorem surjective (f : X ⟶ Y) [Epi f] : Function.Surjective f.hom.hom :=
  (ModuleCat.epi_iff_surjective ((underlying P).map f)).mp inferInstance

theorem exact {S : ShortComplex (GK.{u} P)} (h : S.ShortExact) :
    Function.Exact S.f.hom.hom S.g.hom.hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (h.map_of_exact (underlying P)).exact

/-- The inclusion of the nullspace is a categorical kernel.

Blueprint: harish_chandra.pair_category
-/
def nullspaceIsKernel (f : X ⟶ Y) :
    IsLimit (KernelFork.ofι (f := f) (inclusion (X := X) (f.hom.hom.ker _ _))
      (by
        apply (underlying P).map_injective
        apply ModuleCat.hom_ext
        exact LinearMap.ext fun x ↦ x.property)) := by
  apply isLimitOfReflects (underlying P)
  refine (KernelFork.isLimitMapConeEquiv _ _).symm ?_
  exact ModuleCat.kernelIsLimit ((underlying P).map f)

/-- Projection modulo the image is a categorical cokernel.

Blueprint: harish_chandra.pair_category
-/
def quotientRangeIsCokernel (f : X ⟶ Y) :
    IsColimit (CokernelCofork.ofπ (f := f) (projection (X := Y) (f.hom.hom.range _ _))
      (by
        apply (underlying P).map_injective
        apply ModuleCat.hom_ext
        exact LinearMap.range_mkQ_comp f.hom.hom.toLinearMap)) := by
  apply isColimitOfReflects (underlying P)
  refine (CokernelCofork.isColimitMapCoconeEquiv _ _).symm ?_
  exact ModuleCat.cokernelIsColimit ((underlying P).map f)

end GK

end Langlands.HarishChandra


