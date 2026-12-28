import LanglandsLean.RepresentationTheory.HarishChandra.Modules.MonoformHead
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.MonoformSocle
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualMorphism
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.LongComparison

/-! # The simple image from twisting and contragredience -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V} (h : IsGKModule P ρ σ)
  (Y : GK P) (c : FreeMonoid (K ⊕ g) →* FreeMonoid (K ⊕ g))

set_option quotPrecheck false
local notation "V₀" => (joint ρ σ)
local notation "D" => (joint (dual ρ) (dualLie h))

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

/-- The transpose of the projection to a self-dual quotient, with
the prescribed change of action, embeds the quotient in the target.

Blueprint: harish_chandra.dualizing_image
-/
theorem twisted_projection (a : Representation.Equiv ((D).comp c) Y.obj.ρ)
    (J : GK P) (q : IntertwiningMap V₀ J.obj.ρ) (hq : Function.Surjective q)
    (b : Representation.Equiv J.obj.ρ
      ((joint (dual J.compact) (dualLie J.compatible)).comp c)) :
    ∃ T : IntertwiningMap V₀ Y.obj.ρ, T.ker _ _ = q.ker _ _ := by
  let f : Hom ρ σ J.compact J.differential :=
    mkHom q.toLinearMap
      (fun k x ↦ q.isIntertwining _ _ (FreeMonoid.of (.inl k)) x)
      (fun X x ↦ q.isIntertwining _ _ (FreeMonoid.of (.inr X)) x)
  let t := Hom.contragredient h J.compatible f
  let u : IntertwiningMap ((joint (dual J.compact) (dualLie J.compatible)).comp c)
      ((D).comp c) :=
    ⟨t.toLinearMap,fun w ↦ t.isIntertwining' (c w)⟩
  have hu : Function.Injective u := Hom.contragredient_injective h J.compatible f hq
  let i := a.toIntertwiningMap.comp (u.comp b.toIntertwiningMap)
  have hi : Function.Injective i := a.injective.comp (hu.comp b.injective)
  refine ⟨i.comp q,?_⟩
  ext v
  change i (q v) = 0 ↔ q v = 0
  exact ⟨fun he ↦ hi (he.trans (map_zero i).symm),fun he ↦ by rw [he,map_zero]⟩

/-- If twisting implements contragredience on irreducible admissible
modules and takes the contragredient of the source to the target,
a monoform dual suffices for the image and scalar comparison theorems.

Blueprint: harish_chandra.dualizing_image
-/
theorem dualizing_image (ha : P.group.FiniteMultiplicities ρ)
    (hg : IsFinitelyGeneratedLieAction σ) (hm : IsMonoform D) (hc : Function.Surjective c)
    (hd : ∀ J : GK.{v} P, P.group.FiniteMultiplicities J.compact →
      J.obj.ρ.IsIrreducible → Nonempty (Representation.Equiv J.obj.ρ
        ((joint (dual J.compact) (dualLie J.compatible)).comp c)))
    (a : Representation.Equiv ((D).comp c) Y.obj.ρ) :
    ∃ T : IntertwiningMap V₀ Y.obj.ρ,
      IsGreatest {B : Subrepresentation V₀ | B ≠ ⊤} (T.ker _ _) ∧
      harishChandra P (GK.submodule (X := Y) (T.range _ _)) ∧
      (T.range _ _).toRepresentation.IsIrreducible ∧
      IsLeast {B : Subrepresentation Y.obj.ρ | B ≠ ⊥} (T.range _ _) ∧
      ∀ U : IntertwiningMap V₀ Y.obj.ρ, ∃! z : ℂ, U = z • T := by
  obtain ⟨C,hk,hJ,_⟩ := head_of_dual_monoform h hg hm
  let J := GK.quotient (X := ofActions h) C
  let q : IntertwiningMap V₀ J.obj.ρ := (GK.projection (X := ofActions h) C).hom.hom
  let p : ρ.IntertwiningMap J.compact :=
    ⟨q.toLinearMap,fun k ↦ q.isIntertwining' (FreeMonoid.of (.inl k))⟩
  have hq : Function.Surjective q := C.toSubmodule.mkQ_surjective
  obtain ⟨b⟩ := hd J (ha.of_surjective (h.1.semisimple P.reductive) p hq) hJ
  obtain ⟨T,hT⟩ := twisted_projection h Y c a J q hq b
  have he : q.ker _ _ = C := by
    ext v
    exact Submodule.Quotient.mk_eq_zero C.toSubmodule
  have ht : IsGreatest {B | B ≠ ⊤} (T.ker _ _) := by rw [hT,he]; exact hk
  have hir := irreducible_range T ht
  have hs := ((hm.comp_surjective c hc).of_equiv a.symm).least (T.range _ _)
  have hh := harish_chandra_range h ha Y T ht
  let r : IntertwiningMap V₀ (T.range _ _).toRepresentation :=
    ⟨T.toLinearMap.rangeRestrict,fun w ↦
      LinearMap.ext fun x ↦ Subtype.ext (T.isIntertwining _ _ w x)⟩
  have hmul := (greatest_of_dual_monoform h hm r T.toLinearMap.surjective_rangeRestrict).2
  exact ⟨T,ht,hh,hir,hs,scalar_of_head_multiplicity T hs hmul ht
    (scalar_automorphism (P := P) (T.range _ _).toRepresentation hh)⟩

end Langlands.HarishChandra
