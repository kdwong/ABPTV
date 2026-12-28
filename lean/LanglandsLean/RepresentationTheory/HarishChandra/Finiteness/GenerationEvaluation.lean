import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.CompactDetection
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.FiniteEvaluationForms
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.GeneratingDual

/-! # Finite generation from evaluation on the contragredient -/

noncomputable section

open Langlands.RealCoveringGroups
open scoped Classical

namespace Langlands.HarishChandra.Casimir

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

variable {K g ι : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype ι]
variable {P : HarishChandraPair K g} {z : ι → P.group.Lie}
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
variable {X : ι → g} {d a : ι → ι → ι → ℝ} {l : ι}
  {W E : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup E] [Module ℂ E]
  [Module.Finite ℂ E] {τ : Representation ℂ K W} {δ : g →ₗ⁅ℂ⁆ Module.End ℂ W}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 950000 in
/-- Finite evaluation on a module proves finite generation of its contragredient
partner when the compact spectrum has finite sublevels.

Blueprint: harish_chandra.generation_evaluation
-/
theorem IsCompactForm.generated_evaluation (hz : IsCompactForm.{v,_,_,_} P z)
    (h : IsGKModule P ρ σ) (ha : IsAdapted P z X d a l)
    (hfin : ∀ b, Module.Finite ℂ (sublevel (fun i ↦ σ (P.embedding (z i))) b))
    (q : V →ₗ[ℂ] E) (hsep : ∀ v, (∀ k, q (ρ k v) = 0) → v = 0)
    (he : ∀ i v, q v = 0 → q (σ (X i - P.embedding (z i)) v) = 0)
    (hw : IsGKModule P τ δ)
    (e : Representation.Equiv (joint ρ σ) (joint (dual τ) (dualLie hw))) :
    IsFinitelyGeneratedLieAction δ := by
  let : Module ℝ V := Module.restrictScalars ℝ ℂ V
  let : IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V
  let : Module ℝ E := Module.restrictScalars ℝ ℂ E
  let : IsScalarTower ℝ ℂ E := IsScalarTower.restrictScalars ℝ ℂ E
  have := Module.Finite.trans (R := ℝ) ℂ E
  let p := q.restrictScalars ℝ
  let Y (i) := (σ (X i - P.embedding (z i))).restrictScalars ℝ
  have : Module.Finite ℝ (V ⧸ LinearMap.ker p) :=
    Module.Finite.of_injective p.quotKerEquivRange.toLinearMap p.quotKerEquivRange.injective
  obtain ⟨_,f,r,hf,hr⟩ := finite_evaluation_forms (LinearMap.ker p) Y he
  have hs (v : V) (hv : v ≠ 0) : ∃ k m, f m (ρ k v) ≠ 0 := by
    by_contra! hn
    exact hv (hsep v (fun k ↦ (hf _).mp (hn k)))
  have hh (i m v) : f m (σ (X i) v) - f m (σ (P.embedding (z i)) v) =
      ∑ j, r i m j * f j v := by
    rw [← hr, ← map_sub]
    simp only [Y,map_sub,LinearMap.restrictScalars_apply,LinearMap.sub_apply]
  obtain ⟨b,hb⟩ := hz.detect h ha hs hh hfin
  exact generated_of_dual hw e _ (hfin b) hb

end Langlands.HarishChandra.Casimir
