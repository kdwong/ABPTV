import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.SlopeDescent
import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.ShortestSlope
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.OrdinaryReflection

/-! # Transport of ordinary exponents to the inducing slope -/

noncomputable section

open RootPairing TauCeti Module LieAlgebra

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y} [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]
  {b : R.Base} {J : Set ι} {ζ : X}
  {K g u V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u] [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} [HasCentralRadical ℂ g] [HasCentralRadical ℂ P.group.Lie]
  {ρ : Representation ℂ K V} {σ : ℂ → g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {i : u →ₗ⁅ℂ⁆ g}

local notation "D" => (Dual ℝ X × Dual ℝ X)

universe w₀

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1800000 in
/-- A recurring ordinary weight with Weyl-translated slope can be
carried to the inducing slope by a shortest representative.

Blueprint: unitary_shimura.weyl_ordinary
-/
theorem weyl_ordinary {Z : D → g} {c r : D → ℂ}
    (hζ : IsParabolicallyPositive R b J (R.toLinearMap ζ))
    (hwalls : ∀ j : b.support, Nonempty (MinimalWall.{w₀} P i Z r
      (splitPull R (RootPairing.weylGroup.ofIdx R j))))
    (h : ∀ z, IsGKModule P ρ (σ z))
    {S : Set V} (hS : S.Countable) (hV : Submodule.span ℂ S = ⊤)
    (v : R.weylGroup) (hc : ¬{z : ℂ | IsOrdinaryWeight (σ z) i Z
      (fun y ↦ c y + z * splitValue y (v • ζ))}.Countable) :
    ∃ w : R.weylGroup, w • ζ = v • ζ ∧
      (∀ j ∈ inversions R b w, R.coroot j ∉ Submodule.span ℝ (R.coroot '' J)) ∧
      ∃ C : D → ℂ, (∀ y, C (splitPull R w y) = c y - r y) ∧
      ¬{z : ℂ | IsOrdinaryWeight (σ z) i Z
        (fun y ↦ C y + r y + z * splitValue y ζ)}.Countable := by
  let F (C : D → ℂ) (a : X) := ¬{z : ℂ | IsOrdinaryWeight (σ z) i Z
    (fun y ↦ C y + r y + z * splitValue y a)}.Countable
  have hs (j : b.support) (C a) (hj : RootPairing.weylGroup.ofIdx R j • a ≠ a)
      (hC : F C a) :
      F (fun y ↦ C (splitPull R (RootPairing.weylGroup.ofIdx R j) y))
        (RootPairing.weylGroup.ofIdx R j • a) := by
    obtain ⟨M⟩ := hwalls j
    obtain ⟨y,hy⟩ := splitValue_separates hj
    have he := M.reflect (b := fun y ↦ splitValue y a) (c := fun y ↦ C y + r y)
      h hS hV ⟨y,by rw [splitValue_pull]; exact hy⟩ hC
    simpa only [add_sub_cancel_right,splitValue_pull] using he
  obtain ⟨w,hw,hi⟩ := hζ.shortest_slope v
  have hF : F (fun y ↦ c y - r y) (w • ζ) := by
    unfold F
    simpa only [hw,sub_add_cancel] using hc
  obtain ⟨C,hC,he⟩ := slope_descent hζ F hs hi (fun y ↦ c y - r y) hF
  exact ⟨w,hw,hi,C,he,hC⟩

end Langlands.RealCoveringGroups.StandardIntegral
