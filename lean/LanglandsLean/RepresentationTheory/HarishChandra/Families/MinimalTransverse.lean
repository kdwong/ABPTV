import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalSplitDual
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallFixedSplit
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.SplitTwist

/-! # Realization of every transverse line of inducing parameters -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K C g m I : Type*} [Group K] [Group C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
  {P : HarishChandraPair K g} {M : HarishChandraPair C m}
  {e : PairEmbedding M P} {Y : I → m}

set_option quotPrecheck false
local notation "S₀" => Submodule.span ℂ (Set.range Y)

attribute [local instance] WallLevi.grp WallLevi.ring WallLevi.alg

variable {p q : Type*} [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  {A : Splitting e p} {B : Splitting e q}

set_option maxHeartbeats 1750000 in
/-- Only slopes invariant under the reflection can lie in the wall.

Blueprint: harish_chandra.minimal_transverse
-/
theorem minimal_transverse {Z : I → g} {r : I → ℂ} {s : I → I} {k : K}
    {α : Dual ℂ (Submodule.span ℂ (Set.range Y))}
    (F : WallLevi A B (S₀).subtype α) (hk : k ∈ Set.range F.e.i)
    (h : IsSplitFamily e (S₀).subtype) (he : ∀ y, e.b (Y y) = Z y)
    (hs : ∀ y, P.adjoint k (Z y) = Z (s y))
    (hr : ∀ y, halfTrace A.r (A.t (Y y)) = r y)
    (hn : ∀ z : S₀, (∀ y, killingForm ℂ g (e.b z.val) (e.b (Y y)) = 0) → z = 0)
    (c b : Dual ℂ g) (hb : ∃ y, b (Z (s y)) ≠ b (Z y)) :
    ∃ x w, α w ≠ 0 ∧ ∀ (t : ℂ) y,
      gradingTwist h 0 (x + t • w) (Y y) + r y = c (Z y) + t * b (Z y) := by
  obtain ⟨x,hx⟩ := minimal_split_dual hn (c.comp e.b.toLinearMap -
    (halfTrace A.r).toLinearMap.comp A.t.toLinearMap)
  obtain ⟨w,hw⟩ := minimal_split_dual hn (b.comp e.b.toLinearMap)
  have h₁ (y) : killingForm ℂ g (e.b x.val) (Z y) = c (Z y) - r y := by
    rw [← he,← hr]
    exact hx y
  have h₂ (y) : killingForm ℂ g (e.b w.val) (Z y) = b (Z y) := by
    rw [← he]
    exact hw y
  refine ⟨x,w,?_,fun t y ↦ ?_⟩
  · intro hz
    obtain ⟨y,hy⟩ := hb
    have hh : P.adjoint k (e.b w.val) = e.b w.val := F.fixed_wall k hk w hz
    have hi : P.adjoint k⁻¹ (e.b w.val) = e.b w.val := by
      have h₀ := congrArg (P.adjoint k⁻¹) hh
      rw [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply] at h₀
      exact h₀.symm
    apply hy
    rw [← h₂,← h₂,← hs,Osborne.killing_transport,hi]
  rw [gradingTwist_apply,map_add,map_smul,map_add,map_smul,map_add,map_smul,
    LinearMap.add_apply,LinearMap.smul_apply,Submodule.subtype_apply,Submodule.subtype_apply,
    he,h₁,h₂,smul_eq_mul]
  change 0 + _ + _ = _
  abel

end Langlands.HarishChandra.Parabolic
