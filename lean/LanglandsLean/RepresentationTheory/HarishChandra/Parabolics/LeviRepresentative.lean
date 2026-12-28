import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanChamber
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.SplitCorootDual
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.LeviOpposition
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.LeviWords

/-! # Representatives of the stabilizer inside the compact Levi -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe w₀ κ γ ε

variable {ι X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y}
  {b : R.Base} {J : Set ι}
  {K : Type κ} {g : Type γ} {l : Type ε} {H p u : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}

variable {A : Splitting e p} {a : l} {i : u →ₗ⁅ℂ⁆ g} {N : Set l}

variable (C : CartanChamber.{w₀} b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]

set_option maxHeartbeats 1400000 in
/-- A reduced expression for the stabilizer gives a representative in the
compact Levi. On split directions the resulting action is precomposition.

Blueprint: unitary_shimura.levi_representative
-/
theorem CartanChamber.levi_representative
    (hstab : ∀ k, P.adjoint k (e.b a) = e.b a → ∃ h, k = e.i h)
    {ξ : X} (hξ : IsParabolicallyPositive R b J (R.toLinearMap ξ))
    (w : R.weylGroup) (hw : w ∈ MulAction.stabilizer R.weylGroup ξ) :
    ∃ k, ∀ y, Q.adjoint k (C.H₀ y) = C.H₀ (splitPull R w y) := by
  obtain ⟨L,hL,hlen,h⟩ := exists_reduced_stabilizer_word R b ξ (fun j ↦ hξ.simple j j.property) w hw
  rw [← hL]
  clear hw hL hlen
  induction L with
  | nil =>
    refine ⟨1,fun y ↦ ?_⟩
    rw [wordProd_nil,splitPull_one,map_one,End.one_apply]
  | cons i L ih =>
    obtain ⟨k,hk⟩ := ih (fun j hj ↦ h j (List.mem_cons_of_mem i hj))
    have hi : i.val ∈ J := by
      by_contra hn
      exact (h i List.mem_cons_self).not_gt (hξ.2.2 _ i.property hn)
    obtain ⟨W⟩ := C.wallLevis i
    have ha : P.adjoint W.k (e.b a) = e.b a := by
      have hh := W.representative (C.x,0)
      have hz : C.x (R.root i) = 0 := C.hx.2.1 _ hi
      rwa [splitPull_reflection,hz,zero_smul,sub_zero,C.h₀] at hh
    obtain ⟨u,hu⟩ := hstab W.k ha
    refine ⟨k*u,fun y ↦ ?_⟩
    have hq : Q.adjoint u (C.H₀ y) =
        C.H₀ (splitPull R (RootPairing.weylGroup.ofIdx R i) y) := by
      apply e.faithful
      rw [← e.equivariant,← hu,W.representative]
    rw [wordProd_cons,splitPull_mul,map_mul,End.mul_apply,hq,hk]

end Langlands.RealCoveringGroups.StandardIntegral
