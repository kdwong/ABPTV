import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedLines
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedCone
import LanglandsLean.RepresentationTheory.HarishChandra.Asymptotics.OppositeFrame

/-! # Opposite directions throughout the restricted chamber -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Jacquet

universe v

variable {ι J : Type} {U W K : Type*} {g : Type v} [Fintype ι]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
  {R : RootPairing ι ℝ U W} {Δ : R.Base}
  [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype J]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}

variable [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]
  {S : SplitCartan P Δ Z} {N M : Set g} (B : RestrictedIwasawa S N M)
  {x y : Dual ℝ U}

namespace RestrictedIwasawa

variable [HasCentralRadical ℂ g] {u : Type*} [LieRing u] [LieAlgebra ℂ u]
  {i : u →ₗ⁅ℂ⁆ g} (hi : Submodule.span ℂ (Set.range i) = Submodule.span ℂ M)

include B hi

set_option maxHeartbeats 2400000 in
/-- One fixed Iwasawa decomposition produces the opposite directions at every regular grading.

Blueprint: unitary_shimura.restricted_frame
-/
theorem frame (hx : ∀ j ∈ Δ.support, 0 < x (R.root j)) :
    Nonempty (OppositeFrame.{v} P N i (S.A x)) := by
  let H (j : Δ.support) := -S.A (R.coroot' j)
  obtain ⟨E⟩ := B.extremal hx
  obtain ⟨b,c,hg,hcone,hreal⟩ := B.coefficients hx
  have he (j : J) := iwasawa_projection (P := P) (H := H) (Z := Z)
    (fun l ↦ -killingForm ℂ g (S.A (S.d l))) B.r B.expansion (B.X j) 0
  choose D C hD hE hC using he
  have hsplit (j : Option Δ.support) : ∃ y, j.elim (S.A x) H = S.A y := by
    cases j with
    | none => exact ⟨x,rfl⟩
    | some j => exact ⟨-R.coroot' j,(map_neg S.A _).symm⟩
  refine ⟨⟨Δ.support,J,H,Z,B.X,(fun j ↦ x (B.γ j)),S.compact,E,?_,?_,?_,B.weights x,
    ?_,b,c,D,Matrix.of C,hg,hD,hcone,hreal,?_⟩⟩
  · intro j l
    obtain ⟨u,hu⟩ := hsplit j
    obtain ⟨v,hv⟩ := hsplit l
    rw [hu,hv,S.abelian _ (S.split u) _ (S.split v)]
  · intro j Y hY
    obtain ⟨u,hu⟩ := hsplit j
    obtain ⟨h,c,_,_,hw⟩ := B.roots Y hY
    rw [hu,hw]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hY)
  · intro j
    by_cases hz : B.γ j = 0
    · rw [hz,map_zero]
    exact ((B.opposite_weight hx j).mpr hz).le
  · refine hi.trans ((congrArg (Submodule.span ℂ) B.opposite).trans ?_)
    apply congrArg (Submodule.span ℂ)
    ext Y
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨⟨j.val,(B.opposite_weight hx j.val).mpr j.property⟩,rfl⟩
    rintro ⟨j,rfl⟩
    exact ⟨⟨j.val,(B.opposite_weight hx j.val).mp j.property⟩,rfl⟩
  rw [iwasawa_transverse P B.r B.X B.dual (Matrix.of C) hC]
  exact one_ne_zero

/-- A single pair of split coordinates works throughout the perturbation.

Blueprint: unitary_shimura.restricted_frame
-/
theorem frames {L : Set ι} (hx : IsParabolicallyPositive R.flip Δ.flip L x)
    (hy : ∀ j ∈ Δ.support, 0 < y (R.root j)) (t : ℝ) (ht : 0 < t) :
    Nonempty (OppositeFrame.{v} P N i (S.A x + (t : ℂ) • S.A y)) := by
  have hxy (j) (hj : j ∈ Δ.support) : 0 < (x + t • y) (R.root j) := by
    rw [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (hx.simple j hj) (mul_pos ht (hy j hj))
  have he := B.frame hi hxy
  rw [map_add,map_smul] at he
  exact he

end RestrictedIwasawa

end Langlands.RealCoveringGroups.StandardIntegral
