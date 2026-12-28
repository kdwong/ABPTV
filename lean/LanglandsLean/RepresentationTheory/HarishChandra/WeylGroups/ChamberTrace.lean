import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.NormalizedMinimalTrace
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberCoordinates
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RadicalTraceSum

/-! # The minimal half trace in one orientation -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe w₀ w₁ κ γ ε

variable {ι X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y}
  {b : R.Base} {J : Set ι}
  {K : Type κ} {g : Type γ} {l : Type ε} {H p q u : Type*} [Group H] [Group K]
  [LieRing q] [LieAlgebra ℂ q] [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}

variable {A : Splitting e p} {B : Splitting e q} {a : l} {i : u →ₗ⁅ℂ⁆ g} {N : Set l}

variable (C : CartanChamber.{w₀} b J A a i N)
include C

attribute [local instance] MinimalWallLevi.grp MinimalWallLevi.ring MinimalWallLevi.alg
  MinimalWallLevi.pr MinimalWallLevi.pa

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1400000 in
/-- Restriction of the full minimal half trace to the chosen split Cartan.

Blueprint: unitary_shimura.chamber_trace
-/
theorem CartanChamber.half_trace [R.IsRootSystem] [R.IsCrystallographic] (ho : Opposite A B a)
    {ρ : X} (hρ : IsNilradicalHalfSum N (fun y ↦ C.H₀ (y,0)) ρ)
    (y : Dual ℝ X) :
    C.normalizedTrace.r (y,0) = halfTrace A.r (A.t (C.H₀ (y,0))) + (y ρ : ℂ) := by
  change (if b.support.Nonempty then C.r else fun _ ↦ 0) (y,0) = _
  split
  case isFalse h =>
    have hy : y = 0 := b.toWeightBasis.ext fun j ↦ (h ⟨j,j.property⟩).elim
    have hz : C.Z (0,0) = 0 := by
      simpa only [sub_self] using C.coordinates.1 0 0
    have he : C.H₀ (0,0) = 0 := by
      apply e.faithful
      rw [← C.hZ,hz]
      change C.j 0 = _
      rw [map_zero,map_zero]
    rw [hy,he,map_zero,map_zero,LinearMap.zero_apply,Complex.ofReal_zero,add_zero]
  rename_i h
  obtain ⟨j,hj⟩ := h
  obtain ⟨W⟩ := C.wallLevis ⟨j,hj⟩
  have hm : LinearMap.range (W.A.j.toLinearMap.comp W.A.r.ker.toSubmodule.subtype) =
      Submodule.span ℂ (Set.range i) := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      exact Submodule.subset_span (W.radical v.val v.property)
    · apply Submodule.span_le.mpr
      rintro _ ⟨U,rfl⟩
      obtain ⟨X,hX,h₀⟩ := W.onto U
      exact ⟨⟨X,h₀⟩,hX⟩
  obtain ⟨T,hT,ht⟩ := hρ y
  exact (W.source (y,0)).symm.trans
    ((ho.minimal_half_trace W.A N _ _ (W.inclusion (y,0)) (hm.trans C.hi) T hT).trans
      (congrArg (_ + ·) ht))

end Langlands.RealCoveringGroups.StandardIntegral
