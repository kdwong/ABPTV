import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.GradedPairing
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetEstimate

/-! # The opposite lower ray supplied by evaluation -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V W E : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup E] [Module ℂ E]
  {A : End ℂ V} {M : Set (End ℂ V)} {B : End ℂ W} {N : Set (End ℂ W)}
  {χ : ℂ} {S T : Finset ℝ}
  {ha : ∀ n, power M n ≤ (power M n).comap A}
  {hb : ∀ n, power N n ≤ (power N n).comap B}

/-- The estimate on the evaluation kernel gives an annihilator
of the full ordinary module after adjoining the evaluation root.

Blueprint: harish_chandra.evaluation_ray
-/
theorem ExcludesRay.polynomial {q : V →ₗ[ℂ] E}
    (h : ExcludesRay A M χ (LinearMap.ker q))
    (hw : ∀ v, q (A v) = χ • q v) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ ∀ v, aeval A p v ∈ power M 1 := by
  obtain ⟨p,hp,hp'⟩ := h
  have hn : p ≠ 0 := fun he ↦ hp 0 le_rfl (by rw [he,eval_zero])
  refine ⟨p * (X - C χ),mul_ne_zero hn (X_sub_C_ne_zero χ),fun v ↦ ?_⟩
  rw [map_mul,End.mul_apply]
  apply hp'
  rw [LinearMap.mem_ker,polynomial_weight hw,eval_sub,eval_X,eval_C,sub_self,zero_smul]

/-- Nonzero evaluation at one extremal weight implies occurrence
of the corresponding lower ray in the opposite ordinary quotient.

Blueprint: harish_chandra.evaluation_ray
-/
theorem GradedPairing.of_evaluation (h : GradedPairing ha hb)
    (hM : ∀ Y ∈ M, ∃ c ∈ S, ∀ v, A (Y v) - Y (A v) = (c : ℂ) • Y v)
    (hS : ∀ c ∈ S, 0 < c)
    (hN : ∀ Y ∈ N, ∃ c ∈ T, ∀ v, B (Y v) - Y (B v) = (c : ℂ) • Y v)
    (hT : ∀ c ∈ T, 0 < c)
    (hp : ∃ p : Polynomial ℂ, p ≠ 0 ∧ ∀ v, aeval B p v ∈ power N 1)
    (q : V →ₗ[ℂ] E) (hq : ∃ v, q v ≠ 0) (hw : ∀ v, q (A v) = χ • q v)
    (hk : power M 1 ≤ LinearMap.ker q)
    (he : ExcludesRay A M χ (LinearMap.ker q)) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ f : Dual ℂ W, f ≠ 0 ∧ (∀ v ∈ power N 1, f v = 0) ∧
      ∀ v, f (B v) = (χ - t) • f v := by
  obtain ⟨v,hv⟩ := hq
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero ℂ hv
  refine h.ordinary hM hS (he.polynomial hw) hN hT hp (l.comp q)
    (fun e ↦ hl (LinearMap.congr_fun e v)) ?_ ?_
  · intro w hw
    rw [LinearMap.comp_apply,show q w = 0 from hk hw,map_zero]
  · intro w
    rw [LinearMap.comp_apply,hw,map_smul]
    rfl

end Langlands.HarishChandra.Jacquet
