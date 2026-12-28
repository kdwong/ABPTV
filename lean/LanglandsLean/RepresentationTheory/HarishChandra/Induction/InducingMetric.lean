import LanglandsLean.RepresentationTheory.HarishChandra.Induction.InducingDirection
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberGrading

/-! # The inducing element and the grading of a parabolic -/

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
variable [Finite ι] [R.IsRootSystem] [R.IsCrystallographic]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace CartanChamber
include C

/-- The character of the inducing direction restricts to the prescribed weight.

Blueprint: unitary_shimura.inducing_metric
-/
theorem inducing_metric (μ : leviSpace R J) (y : Dual ℝ X) :
    killingForm ℂ g (e.b (C.inducingDirection μ)) (e.b (C.H₀ (y,0))) = (y μ.val : ℂ) :=
  C.metric_dual.choose_spec.1 μ.val y

set_option maxHeartbeats 1350000 in
/-- The Killing weight of the grading is strictly positive off the Levi and recovers it.

Blueprint: unitary_shimura.inducing_metric
-/
theorem inducing_grade {ξ : X}
    (hk : ∀ y, killingForm ℂ g (e.b a) (e.b (C.H₀ (y,0))) = (y ξ : ℂ)) :
    ∃ hξ : IsParabolicallyPositive R b J (R.toLinearMap ξ),
      C.inducingDirection ⟨ξ,(mem_leviSpace _ _ _).mpr hξ.2.1⟩ = a := by
  have hu (μ : X) (h : ∀ y : Dual ℝ X, (y μ : ℂ) = (y ξ : ℂ)) : μ = ξ := by
    by_contra hn
    obtain ⟨y,hy⟩ := Module.Projective.exists_dual_ne_zero ℝ (sub_ne_zero.mpr hn)
    apply hy
    rw [map_sub,sub_eq_zero]
    exact Complex.ofReal_injective (h y)
  obtain ⟨ζ,⟨hp,hζ⟩,_⟩ := C.grading
  have he := hu ζ fun y ↦
    (splitValue_real y ζ).symm.trans ((hζ (y,0)).symm.trans (hk y))
  refine ⟨he ▸ hp,?_⟩
  obtain ⟨μ,hμ⟩ := C.metric_dual.choose.surjective C.x
  have ht := hu μ fun y ↦ by
    have hv := C.metric_dual.choose_spec.1 μ y
    rw [hμ,C.h₀,hk] at hv
    exact hv.symm
  change C.H₀ (C.metric_dual.choose ξ,0) = a
  rw [← ht,hμ,C.h₀]

/-- Every relative parameter gives a split direction in the span of the Levi face.

Blueprint: unitary_shimura.inducing_metric
-/
theorem inducing_face (μ : leviSpace R J) :
    ∃ y : Dual ℝ X, (∀ i ∈ J, y (R.root i) = 0) ∧ C.inducingDirection μ = C.H₀ (y,0) := by
  refine ⟨C.metric_dual.choose μ.val,fun i hi ↦ ?_,rfl⟩
  obtain ⟨d,hp,h⟩ := C.metric_dual.choose_spec.2 ⟨i,C.hx.1 hi⟩
  have he : 2 * R.toLinearMap μ.val (R.coroot i) = d * (C.metric_dual.choose μ.val) (R.root i) :=
    h μ.val
  rw [(mem_leviSpace _ _ _).mp μ.property i hi,mul_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hp.ne'

end CartanChamber
end Langlands.RealCoveringGroups.StandardIntegral
