import LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericAlong
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Algebra.Polynomial

/-! # Limits on a generic line through a specialization -/

noncomputable section

open Module Filter Topology

namespace Langlands.HarishChandra

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω] {S : Set Ω} {x w : Ω}

local notation "R" => Algebra.adjoin ℂ (Set.range (fun b : Dual ℂ Ω ↦ (b : Ω → ℂ)))

private theorem continuous_along (p : Ω → ℂ) (hp : p ∈ R) (x w : Ω) :
    Continuous (fun t : ℂ ↦ p (x + t • w)) := by
  obtain ⟨q,hq⟩ := (mem_polynomial_line _).mp (polynomial_along p hp x w)
  exact (funext hq).symm ▸ q.continuous

/-- Coefficientwise regularity in all parameters gives a limit
along each line on the stated domain.

Blueprint: harish_chandra.regular_limit
-/
theorem HasRegularValue.tendsto_along {f : Ω → ℂ} {a : ℂ} (h : HasRegularValue R S x f a)
    (w : Ω) :
    Tendsto (fun t : ℂ ↦ f (x + t • w)) (𝓝[{t : ℂ | x + t • w ∈ S}] 0) (𝓝 a) := by
  obtain ⟨p,hp,q,hq,hn,he,ha⟩ := h
  have ht (d : Ω → ℂ) (hd : d ∈ R) :
      Tendsto (fun t : ℂ ↦ d (x + t • w)) (𝓝[{t : ℂ | x + t • w ∈ S}] 0) (𝓝 (d x)) := by
    simpa only [zero_smul,add_zero] using
      ((continuous_along d hd x w).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := {t : ℂ | x + t • w ∈ S}))
  have hv := (ht q hq).div (ht p hp) hn
  rw [← ha,mul_div_cancel_left₀ _ hn] at hv
  refine hv.congr' ?_
  filter_upwards [self_mem_nhdsWithin, (ht p hp).eventually_ne hn] with t ht he'
  exact (div_eq_iff he').mpr ((he _ ht).symm.trans (mul_comm _ _))

/-- A generic direction approaches every parameter.

Blueprint: harish_chandra.regular_limit
-/
theorem IsGenericAlong.cluster (h : IsGenericAlong w S) (x : Ω) :
    (𝓝[{t : ℂ | x + t • w ∈ S}] 0).NeBot := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  have hd : Dense {t : ℂ | x + t • w ∈ S} := by
    simpa only [Set.compl_ofPred,not_not] using (h x).dense_compl ℂ
  exact hd _

end Langlands.HarishChandra
