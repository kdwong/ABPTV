import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.InnerFixedFace
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberCoordinates
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.VanishingRestrictions

/-! # The compact stabilizer fixes the span of a restricted face -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe κ γ ε

variable {ι X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y}
  {b : R.Base} {J : Set ι}
  {K : Type κ} {g : Type γ} {l : Type ε} {H p u : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}

variable {A : Splitting e p} {a : l} {i : u →ₗ⁅ℂ⁆ g} {N : Set l}

section

variable (C : CartanRootData b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic]


set_option maxHeartbeats 2400000 in
/-- The conclusion holds for every compact component.

Blueprint: unitary_shimura.presentation_fixed_face
-/
theorem CartanRootData.fixed_face {x y : Dual ℝ X}
    (hx : IsParabolicallyPositive R.flip b.flip J x)
    (hy : ∀ j ∈ J, y (R.root j) = 0)
    {k : K} (h : P.adjoint k (e.b (C.H₀ (x,0))) = e.b (C.H₀ (x,0))) :
    P.adjoint k (e.b (C.H₀ (y,0))) = e.b (C.H₀ (y,0)) := by
  obtain ⟨u,hu,hU⟩ := C.inner k
  have hl (X Y) : u ⁅X,Y⁆ = ⁅u X,u Y⁆ := by
    apply C.injective
    rw [← hU,C.j.map_lie,P.map_lie,hU,hU,← C.j.map_lie]
  have he : u (C.Z (x,0)) = C.Z (x,0) := C.injective (by rw [← hU,C.hZ,h])
  obtain ⟨B,hB⟩ := C.positive_base
  obtain ⟨h₁,h₂,_,hr⟩ := C.coordinates
  have hp (z : Dual ℝ X) (hz : ∀ j ∈ b.support, 0 ≤ z (R.root j)) (w) (hw : w ∈ B.support) :
      0 ≤ (w.val (C.Z (z,0))).re := by
    rcases hB w hw with h | ⟨m,hm,c,hc,h⟩
    · rw [h z,Complex.zero_re]
    rw [h z,Complex.ofReal_re]
    refine mul_nonneg hc (hm.induction_on_add hz ?_)
    intro j l n hn hj hl
    rw [hn,map_add]
    exact add_nonneg hj (hz l hl)
  have hv (α : C.t.root) : α.val (C.Z (x,0)) = 0 → α.val (C.Z (y,0)) = 0 := by
    refine vanishing_restrictions (b := b) B (fun z ↦ C.Z (z,0)) h₁ h₂ ?_ hx hy (hr y) α
    exact fun w hw z hz ↦ hp z (fun j hj ↦ (hz j hj).le) w hw
  have ht := inner_fix_face C.t B (H := C.Z (x,0)) (Y := C.Z (y,0)) u hu hl he
    (hp x hx.simple) (hr x) (hr y) hv
  rw [← C.hZ,hU,ht]

end

section

variable (C : CartanPresentation b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic]

/-- The same assertion for a Cartan presentation.

Blueprint: unitary_shimura.presentation_fixed_face
-/
theorem CartanPresentation.fixed_face {x y : Dual ℝ X}
    (hx : IsParabolicallyPositive R.flip b.flip J x)
    (hy : ∀ j ∈ J, y (R.root j) = 0)
    {k : K} (h : P.adjoint k (e.b (C.H₀ (x,0))) = e.b (C.H₀ (x,0))) :
    P.adjoint k (e.b (C.H₀ (y,0))) = e.b (C.H₀ (y,0)) :=
  C.toCartanRootData.fixed_face hx hy h

end

end Langlands.RealCoveringGroups.StandardIntegral
