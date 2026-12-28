import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetEvaluation
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.InductionExact

/-! # Cokernels of morphisms induced in stages -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic.Splitting

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {H K p l g E F W : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] [AddCommGroup W] [Module ℂ W]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  (A : Splitting e p) (ν : LieCharacter ℂ l)
  {η : Representation ℂ H E} {τ : Representation ℂ H F} {π : Representation ℂ H W}
  {d : l →ₗ⁅ℂ⁆ Module.End ℂ E} {δ : l →ₗ⁅ℂ⁆ Module.End ℂ F} {a : l →ₗ⁅ℂ⁆ Module.End ℂ W}
  (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000

local notation "I" => inducedHom P e.i A.j A.r ν

include hν hν₀

/-- The splitting gives the compatibility needed for surjectivity.

Blueprint: harish_chandra.induced_cokernel
-/
theorem induced_surjective (h : IsGKModule Q η d) (f : Hom η d τ δ)
    (hf : Function.Surjective f) : Function.Surjective (I f) := by
  apply inducedHom_surjective P e.i A.j A.r ν h e.pull e.point A.sum _ _ f hf
  · intro Y Z h
    obtain ⟨U,rfl,rfl⟩ := A.intersection Y Z h
    exact ⟨U, A.rt _, by rw [A.rt, hν₀, A.halfTrace_compact, add_zero], e.tangent U⟩
  · intro k Y
    obtain ⟨U,hu,hr⟩ := A.stable k Y
    exact ⟨U, hu, hr, by rw [hr, hν, A.halfTrace_invariant k Y U hu]⟩

/-- Exactness at the middle term, allowing a kernel for the first map.

Blueprint: harish_chandra.induced_cokernel
-/
theorem induced_cokernel (h : IsGKModule Q η d) (h' : IsGKModule Q τ δ)
    (f : Hom η d τ δ) (q : Hom τ δ π a) (hex : Function.Exact f q)
    (hq : Function.Surjective q) :
    Function.Exact (I f) (I q) ∧ Function.Surjective (I q) := by
  refine ⟨?_, A.induced_surjective ν hν hν₀ h' q hq⟩
  let J := GK.submodule (X := ofActions h') (f.range _ _)
  let r : Hom η d J.compact J.differential :=
    mkHom f.toLinearMap.rangeRestrict
      (fun k x ↦ Subtype.ext ((Hom.group f).isIntertwining _ _ k x))
      (fun X x ↦ Subtype.ext (Hom.lie f X x))
  let j : Hom J.compact J.differential τ δ :=
    mkHom (f.range _ _).toSubmodule.subtype (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hj : Function.Exact j q := by
    intro y
    rw [hex y]
    exact ⟨fun hy ↦ ⟨⟨y,hy⟩,rfl⟩,fun ⟨x,hx⟩ ↦ hx ▸ x.property⟩
  have hs := A.induced_surjective ν hν hν₀ h r f.toLinearMap.surjective_rangeRestrict
  have ht : Function.Exact (I j) (I q) :=
    PairInduction.map_exact P (inclusion e.i A.j) (twistHom A.r ν j)
      (twistHom A.r ν q) (f.range _ _).toSubmodule.subtype_injective hj
  have he : I f = (I j).comp (I r) :=
    PairInduction.map_comp P (inclusion e.i A.j) (twistHom A.r ν r) (twistHom A.r ν j)
  intro v
  rw [ht v, he]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := hs y
    exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨I r x,rfl⟩

end Langlands.HarishChandra.Parabolic.Splitting
