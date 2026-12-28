import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.PeriodFrequency
import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.InvariantCoefficient

/-! # Periodic compact one-parameter subgroups -/

noncomputable section

open Real Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Casimir

variable {K : Type*} [Group K]

set_option maxHeartbeats 1100000 in
/-- Periodicity on a compact circle forces integral coordinate frequencies.

Blueprint: harish_chandra.period_direction
-/
theorem period_direction (G : ComplexAffineGroup K) (Y : G.Lie)
    (γ : ℝ → K) (h₀ : γ 0 = 1) (hp : γ (2 * π) = 1)
    (hm : ∀ s t, γ (s + t) = γ s * γ t)
    (hd : ∀ a, HasDerivAt (fun t ↦ G.point (γ t) a) (G.tangent Y a) 0) :
    IsIntegralDirection G Y := by
  intro s a ha he
  have hn : ∃ k, G.point k a ≠ 0 := by
    by_contra! hz
    exact ha (G.separates fun k ↦ (hz k).trans (map_zero _).symm)
  obtain ⟨k,hk⟩ := hn
  let f (t : ℝ) := G.point (k * γ t) a
  refine period_frequency (f := f) s (by unfold f; rw [h₀,mul_one]; exact hk)
    (by unfold f; rw [hp,h₀]) ?_
  intro t
  obtain ⟨b,hb,ht⟩ := Orbit.invariant_value G Y a (k * γ t)
  have hh := hd b
  rw [ht,he,map_smul,smul_eq_mul,← sub_self t] at hh
  have hc := hh.scomp (h := fun x : ℝ ↦ x - t) t ((hasDerivAt_id' t).sub_const t)
  have hx (x : ℝ) : t + (x - t) = x := by rw [add_comm,sub_add_cancel]
  simp only [Function.comp_def,hb,mul_assoc,← hm,hx,one_smul] at hc
  rw [mul_assoc]
  exact hc

/-- A finite family of compact periods supplies the integral span.

Blueprint: harish_chandra.period_direction
-/
theorem period_span {g ι : Type*} [LieRing g] [LieAlgebra ℂ g] [Fintype ι]
    (P : HarishChandraPair K g) (z : ι → P.group.Lie)
    (S : Finset P.group.Lie) (hs : Submodule.span ℂ (S : Set P.group.Lie) = ⊤)
    (hr : ∀ Y ∈ S, ∃ t : ι → ℝ, Y = ∑ i, (t i : ℂ) • z i)
    (hc : ∀ Y ∈ S, ∃ γ : ℝ → K, γ 0 = 1 ∧ γ (2 * π) = 1 ∧
      (∀ s t, γ (s + t) = γ s * γ t) ∧
      ∀ a, HasDerivAt (fun t ↦ P.group.point (γ t) a) (P.group.tangent Y a) 0) :
    HasIntegralSpan P z := by
  refine ⟨S,hs,fun Y hY ↦ ⟨?_,hr Y hY⟩⟩
  obtain ⟨γ,h₀,hp,hm,hd⟩ := hc Y hY
  exact period_direction P.group Y γ h₀ hp hm hd

end Langlands.HarishChandra.Casimir
