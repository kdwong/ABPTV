import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.OrbitIdeals
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Abel

/-! # Polynomial variation in a finite dimensional associative algebra -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Orbit

variable {K ι A : Type*} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
  {F : ι → K → ℂ} (T : K → A) (a : A)
  (hd : ∀ l : Dual ℂ A, ∃ i, ∀ k, l (T k - a) = F i k)

include hd

set_option maxHeartbeats 850000 in
/-- The first variation modulo the square of the coordinate ideal.
No commutation of the perturbed operator with the original one is assumed.

Blueprint: harish_chandra.polynomial_variation
-/
theorem polynomial_variation (p : Polynomial ℂ) :
    (∀ l : Dual ℂ A, (fun k ↦ l (aeval (T k) p - aeval a p)) ∈ first F) ∧
    ∀ l : Dual ℂ A, (∀ u, l (u * a) = l (a * u)) →
      (fun k ↦ l (aeval (T k) p - aeval a p) -
        l (aeval a (derivative p) * (T k - a))) ∈ second F := by
  let D := fun k ↦ T k - a
  let Δ := fun (p : Polynomial ℂ) k ↦ aeval (T k) p - aeval a p
  have hΔ (p : Polynomial ℂ) (k) :
      Δ (p*X) k = Δ p k * a + aeval a p * D k + Δ p k * D k := by
    simp only [Δ,D,map_mul,aeval_X,mul_sub,sub_mul]
    abel
  have hX (p : Polynomial ℂ) : aeval a (derivative (p*X)) =
      a * aeval a (derivative p) + aeval a p := by
    rw [derivative_mul,derivative_X,mul_one,mul_comm _ X,map_add,map_mul,aeval_X]
  induction p using Polynomial.induction_on with
  | C c =>
    simp only [aeval_C,sub_self,derivative_C,map_zero,zero_mul]
    exact ⟨fun _ ↦ (first F).zero_mem,fun _ _ ↦ (second F).zero_mem⟩
  | add p q hp hq =>
    have he (k) : Δ (p+q) k = Δ p k + Δ q k := by simp only [Δ,map_add]; abel
    constructor
    · intro l
      change (fun k ↦ l (Δ (p+q) k)) ∈ first F
      simp only [he,map_add]
      exact (first F).add_mem (hp.1 l) (hq.1 l)
    · intro l hl
      have eq : (fun k ↦ l (Δ (p+q) k) - l (aeval a (derivative (p+q)) * D k)) =
          (fun k ↦ l (Δ p k) - l (aeval a (derivative p) * D k)) +
          (fun k ↦ l (Δ q k) - l (aeval a (derivative q) * D k)) := by
        funext k
        simp only [he,map_add,add_mul,Pi.add_apply]
        abel
      exact eq.symm ▸ (second F).add_mem (hp.2 l hl) (hq.2 l hl)
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc]
    let p := C c * X^n
    have ho (l : Dual ℂ A) : (fun k ↦ l (Δ p k * D k)) ∈ second F :=
      attach_delta (δ := D) (U := Δ p) hd ih.1 l
    constructor
    · intro l
      obtain ⟨i,hi⟩ := hd (l.comp (LinearMap.mulLeft ℂ (aeval a p)))
      have he : (fun k ↦ l (aeval a p * D k)) ∈ first F := by
        change (fun k ↦ (l.comp (LinearMap.mulLeft ℂ (aeval a p))) (T k - a)) ∈ first F
        rw [funext hi]
        exact coordinate F i
      change (fun k ↦ l (Δ (p*X) k)) ∈ first F
      simp only [hΔ,map_add]
      exact (first F).add_mem ((first F).add_mem (ih.1 (l.comp (LinearMap.mulRight ℂ a))) he)
        (second_le_first F (ho l))
    · intro l hl
      let f := l.comp (LinearMap.mulRight ℂ a)
      have hf (u) : f (u * a) = f (a * u) := by
        change l (u * a * a) = l (a * u * a)
        rw [hl (u*a),mul_assoc]
      have eq : (fun k ↦ l (Δ (p*X) k) - l (aeval a (derivative (p*X)) * D k)) =
          (fun k ↦ f (Δ p k) - f (aeval a (derivative p) * D k)) +
          (fun k ↦ l (Δ p k * D k)) := by
        funext k
        rw [hΔ,hX,add_mul,mul_assoc a,map_add,map_add,map_add,Pi.add_apply]
        change _ = l (Δ p k * a) - l (aeval a (derivative p) * D k * a) + _
        rw [hl (aeval a (derivative p) * D k)]
        abel
      exact eq.symm ▸ (second F).add_mem (ih.2 f hf) (ho l)

end Langlands.HarishChandra.Orbit
