import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.FaceOpposition
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.PresentationFixedFace
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalRelativeWeights
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberInvolution

/-! # Every grading in the open face determines the same opposite splittings -/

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

variable (C : CartanPresentation b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]


variable {p' q' : Type*} [LieRing p'] [LieAlgebra ℂ p'] [LieRing q'] [LieAlgebra ℂ q']
  {U : Splitting e p'} {V : Splitting e q'}

set_option maxHeartbeats 2300000 in
/-- Independence of the choice of a positive grading.

Blueprint: unitary_shimura.presentation_opposition
-/
theorem CartanPresentation.face_opposition {x y : Dual ℝ X}
    (hx : IsParabolicallyPositive R.flip b.flip J x)
    (hy : IsParabolicallyPositive R.flip b.flip J y)
    (θ : g ≃ₗ⁅ℂ⁆ g) (ht : ∀ z, θ (e.b (C.H₀ (z,0))) = -e.b (C.H₀ (z,0)))
    (ho : Opposite U V (C.H₀ (x,0))) : Opposite U V (C.H₀ (y,0)) := by
  obtain ⟨L,hL,_⟩ := C.split_coordinates
  have hD (z) : (-L) z = e.b (C.H₀ (z,0)) := by rw [LinearMap.neg_apply,hL,neg_neg]
  obtain ⟨δ,hδ⟩ := restricted_interior b
  have hr := C.minimal_relative_weights (-L) hD θ (fun z ↦ by rw [hD,ht]) hδ
  refine hr.face_opposition (hD x) (hD y) (fun j ↦ ?_) ho (fun k ↦ e.faithful ?_)
  · have hj := (Base.isPos_flip_iff R b j.val).mpr j.property
    by_cases he : R.root j.val ∈ Submodule.span ℝ (R.root '' J)
    · exact Or.inl ⟨(hx.zero_iff hj).mpr he,(hy.zero_iff hj).mpr he⟩
    exact Or.inr (mul_pos (hx.outside hj he) (hy.outside hj he))
  rw [← e.equivariant]
  exact C.fixed_face hx hy.2.1 (by rw [e.equivariant,ho.fixed])

end Langlands.RealCoveringGroups.StandardIntegral
