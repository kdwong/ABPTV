import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.RelativeDirection
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalRadicalsSpan
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RelativeWeights

/-! # All the relative weights on the Levi parameter space -/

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

variable {I : Type*} [Fintype I] {Z : I → P.group.Lie} {S : SplitCartan P b Z}

universe w₁

variable {p' u' : Type*} [LieRing p'] [LieAlgebra ℂ p'] [LieRing u'] [LieAlgebra ℂ u']
  {B : Splitting e p'} {i' : u' →ₗ⁅ℂ⁆ g} {M : Set l}

variable {N' M' : Set g} [HasCentralRadical ℂ g]

set_option maxHeartbeats 2300000 in
/-- Restriction of the two minimal radicals gives the entire relative arrangement.

Blueprint: unitary_shimura.inducing_weights
-/
theorem CartanChamber.inducing_weights {ξ : X}
    (F : CartanChamber.{w₁} b J B (-a) i' M)
    (hξ : IsParabolicallyPositive R b J (R.toLinearMap ξ))
    (W : RestrictedIwasawa S N' M')
    (hA : ∀ y, S.A y = -e.b (C.H₀ (y,0)))
    (hneg : ∀ y, F.H₀ (y,0) = -C.H₀ (y,0))
    (hC : Submodule.span ℂ (Set.range i) = Submodule.span ℂ M')
    (hi : Submodule.span ℂ (Set.range i') = Submodule.span ℂ N') :
    HasRelativeWeights ((e.b.toLinearMap.restrictScalars ℝ).comp C.inducingDirection)
      (fun t : ↥(relativeWalls R J ξ) ↦ t.val) := by
  have hn : ∀ Y ∈ M', ∃ h : ι, ∃ c : ℝ, b.IsPos h ∧ 0 < c ∧
      ∀ x, ⁅S.A x,Y⁆ = -((c * x (R.root h) : ℝ) : ℂ) • Y := by
    rw [W.opposite]
    rintro _ ⟨j,rfl⟩
    obtain he|⟨h,c,hh,hc,he⟩ := W.positive j.val
    · exact False.elim (j.property he)
    refine ⟨h,c,hh,hc,fun x ↦ ?_⟩
    rw [W.weights,he,map_smul,smul_eq_mul]
  have ht := C.minimal_radicals_span F hA hneg hC hi W.roots hn
  let D := (e.b.toLinearMap.restrictScalars ℝ).comp C.inducingDirection
  have hd (μ : leviSpace R J) : D μ = -S.A (C.metric_dual.choose μ.val) := by
    rw [hA,neg_neg];rfl
  unfold HasRelativeWeights
  rw [← ht]
  refine sup_le (sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)) ?_
  · intro Y hy
    obtain ⟨h,c,hh,hc,he⟩ := W.roots Y hy
    obtain ⟨f,hf,hv⟩ := C.relative_direction hξ hh (neg_ne_zero.mpr hc.ne')
    refine Submodule.subset_span ⟨f,hf,fun μ ↦ ?_⟩
    change ⁅D μ,Y⁆ = _
    rw [hd,neg_lie,he,← hv,neg_mul,Complex.ofReal_neg,neg_smul]
  · intro Y hy
    obtain ⟨h,c,hh,hc,he⟩ := hn Y hy
    obtain ⟨f,hf,hv⟩ := C.relative_direction hξ hh hc.ne'
    refine Submodule.subset_span ⟨f,hf,fun μ ↦ ?_⟩
    change ⁅D μ,Y⁆ = _
    rw [hd,neg_lie,he,hv,neg_smul,neg_neg]
  intro Y hy
  rw [Submodule.mem_iInf] at hy
  have he (w) : ⁅S.A w,Y⁆ = 0 := hy w
  refine Submodule.subset_span ⟨0,Or.inl rfl,fun μ ↦ ?_⟩
  change ⁅D μ,Y⁆ = _
  rw [hd,neg_lie,he,neg_zero,LinearMap.zero_apply,Complex.ofReal_zero,zero_smul]

end Langlands.RealCoveringGroups.StandardIntegral
