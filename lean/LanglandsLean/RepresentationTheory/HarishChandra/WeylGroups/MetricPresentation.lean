import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.PresentationOpposition
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.InducingDirection

/-! # The positive parameter determines a grading in the prescribed open face -/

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


variable {q : Type*} [LieRing q] [LieAlgebra ℂ q] {B : Splitting e q} {ξ : X}

omit [R.IsReduced] [R.flip.IsReduced] in
set_option maxHeartbeats 1350000 in
/-- The inverse Killing map identifies the two open faces.

Blueprint: unitary_shimura.metric_presentation
-/
theorem CartanPresentation.metric_face
    (hξ : IsParabolicallyPositive R b J (R.toLinearMap ξ)) :
    IsParabolicallyPositive R.flip b.flip J (C.metric_dual.choose ξ) := by
  refine ⟨hξ.1,fun j hj ↦ ?_,fun j hj hj' ↦ ?_⟩
  · obtain ⟨d,hd,h⟩ := C.metric_dual.choose_spec.2 ⟨j,hξ.1 hj⟩
    have he : 2 * R.toLinearMap ξ (R.coroot j) =
        d * (C.metric_dual.choose ξ) (R.root j) := h ξ
    rw [hξ.2.1 j hj,mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hd.ne'
  · obtain ⟨d,hd,h⟩ := C.metric_dual.choose_spec.2 ⟨j,hj⟩
    have he : 2 * R.toLinearMap ξ (R.coroot j) =
        d * (C.metric_dual.choose ξ) (R.root j) := h ξ
    have hp := mul_pos (show (0 : ℝ) < 2 from zero_lt_two) (hξ.2.2 j hj hj')
    rw [he] at hp
    exact pos_of_mul_pos_right hp hd.le

set_option maxHeartbeats 3300000 in
/-- The original grading and the real parameter may be chosen independently.

Blueprint: unitary_shimura.metric_presentation
-/
theorem CartanPresentation.metric_presentation
    (ho : Opposite A B a)
    (hξ : IsParabolicallyPositive R b J (R.toLinearMap ξ))
    (θ : g ≃ₗ⁅ℂ⁆ g) (ht : ∀ z, θ (e.b (C.H₀ (z,0))) = -e.b (C.H₀ (z,0))) :
    ∃ (c : l) (D : CartanPresentation b J A c i N),
      D.H₀ = C.H₀ ∧ D.inducingDirection = C.inducingDirection ∧
      (∀ y, killingForm ℂ g (e.b c) (e.b (D.H₀ (y,0))) = (y ξ : ℂ)) ∧
      Opposite A B c ∧
      (∀ k, P.adjoint k (e.b c) = e.b c ↔ P.adjoint k (e.b a) = e.b a) ∧
      ∀ {p' q' : Type γ} [LieRing p'] [LieAlgebra ℂ p'] [LieRing q'] [LieAlgebra ℂ q']
        {U : Splitting e p'} {V : Splitting e q'}, Opposite U V c → Opposite U V a := by
  let x := C.metric_dual.choose ξ
  let c := C.H₀ (x,0)
  have hx := C.metric_face hξ
  have hc : Opposite A B c := C.face_opposition C.hx hx θ ht (by rw [C.h₀];exact ho)
  have hh : Submodule.span ℂ (Set.range i) =
      Submodule.span ℂ (A.positiveDirections c ∪ e.b '' N) := by
    rw [C.hi,Submodule.span_union,Submodule.span_union,← ho.radical_range,← hc.radical_range]
  let D : CartanPresentation b J A c i N := { C with hi := hh, x := x, h₀ := rfl, hx := hx }
  refine ⟨c,D,rfl,rfl,C.metric_dual.choose_spec.1 ξ,hc,fun k ↦ ?_,?_⟩
  · rw [← C.h₀]
    exact ⟨C.fixed_face hx C.hx.2.1,C.fixed_face C.hx hx.2.1⟩
  intro p' q' _ _ _ _ U V h
  rw [← C.h₀]
  exact C.face_opposition hx C.hx θ ht h

end Langlands.RealCoveringGroups.StandardIntegral
