import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPullback
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.WeightFiltration
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.InducedCokernel

/-! # Pullback for an induced morphism -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic.Splitting

open Jacquet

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

local notation "O" => (induction A.r ν π a P e.i A.j)
local notation "Y" => (induction A.r ν τ δ P e.i A.j)

include hν hν₀ in
/-- An ordinary weight excluded from the induced cokernel is detected
on the induced image.

Blueprint: harish_chandra.induced_pullback
-/
theorem induced_pullback (h : IsGKModule Q η d) (h' : IsGKModule Q τ δ)
    (f : Hom η d τ δ) (q : Hom τ δ π a) (hex : Function.Exact f q)
    (hq : Function.Surjective q) {S : Set ℝ}
    {N : Set (FreeMonoid (K ⊕ g))} {u : FreeMonoid (K ⊕ g)} {χ : ℂ}
    (hs : HasWeightFiltration ((O).obj.ρ u) ((O).obj.ρ '' N) ⊤ S)
    (hb : ∀ r ∈ S, r < -χ.re) :
    Set.InjOn (I f).toLinearMap.dualMap (eigenforms (Y).obj.ρ N u χ : Set _) := by
  obtain ⟨ht,ho⟩ := A.induced_cokernel ν hν hν₀ h h' f q hex hq
  exact pullback_injective (I f) (I q) ho (fun v hv ↦ (ht v).mp hv) (hs.vanishing hb)

end Langlands.HarishChandra.Parabolic.Splitting
