import Mathlib.RingTheory.Filtration
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

/-! # Euler derivations on powers of a maximal ideal -/

noncomputable section

namespace Langlands.HarishChandra.Orbit

variable {A : Type*} [CommRing A] [Algebra ℂ A] (m : Ideal A) (T : Module.End ℂ A)
  (hm : ∀ x y, T (x * y) = T x * y + x * T y)
  (ht : ∀ x ∈ m, T x - x ∈ m ^ 2)

include hm ht

/-- The Euler derivation acts by the degree on each positive graded piece.

Blueprint: harish_chandra.euler_derivation
-/
theorem euler_power (n : ℕ) {x : A} (hx : x ∈ m ^ (n+1)) :
    T x - ((n+1 : ℕ) : A) * x ∈ m ^ (n+2) := by
  induction n generalizing x with
  | zero =>
    rw [pow_one] at hx
    simpa using ht x hx
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun u hu v hv ↦ ?_) (fun u v hu hv ↦ ?_)
    · have h₁ := Ideal.mul_mem_mul (ih hu) hv
      rw [← pow_succ] at h₁
      have h₂ := Ideal.mul_mem_mul hu (ht v hv)
      rw [← pow_add] at h₂
      have he : T (u*v) - ((n.succ+1 : ℕ) : A) * (u*v) =
          (T u - ((n+1 : ℕ) : A)*u)*v + u*(T v - v) := by
        rw [hm]
        push_cast
        ring
      rw [he]
      exact Ideal.add_mem _ h₁ h₂
    · rw [map_add,mul_add,add_sub_add_comm]
      exact Ideal.add_mem _ hu hv

/-- If $T(I)$ is contained in the product of $m$ with $I$, the ideal
is in every power of $m$.

Blueprint: harish_chandra.euler_derivation
-/
theorem euler_ideal (I : Ideal A) (hi : I ≤ m) (hs : ∀ x ∈ I, T x ∈ m * I)
    (n : ℕ) : I ≤ m ^ (n+1) := by
  induction n with
  | zero => rwa [pow_one]
  | succ n ih =>
    intro x hx
    have h : T x ∈ m ^ (n+2) := by
      rw [pow_succ']
      exact Ideal.mul_mono le_rfl ih (hs x hx)
    have he := euler_power m T hm ht n (ih hx)
    have h' := (m ^ (n+2) : Ideal A).sub_mem h he
    rw [sub_sub_cancel] at h'
    have hsm : ((n+1 : ℕ) : ℂ) • x ∈ (m ^ (n+2) : Ideal A) := by
      rw [Algebra.smul_def,map_natCast]
      exact h'
    have hz : ((n+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    simpa only [inv_smul_smul₀ hz] using!
      ((m ^ (n+2) : Ideal A).restrictScalars ℂ).smul_mem (((n+1 : ℕ) : ℂ)⁻¹) hsm

/-- A stable ideal in the point ideal must vanish on each component
through that point.

Blueprint: harish_chandra.euler_derivation
-/
theorem euler_contradiction [IsNoetherianRing A] (I : Ideal A) (hi : I ≤ m)
    (hs : ∀ x ∈ I, T x ∈ m * I) (hm' : m ≠ ⊤) (p : Ideal A) [hp : p.IsPrime] (h : p ≤ m) :
    I ≤ p := by
  intro x hx
  have hx' : x ∈ (⨅ n : ℕ, m ^ n • ⊤ : Submodule A A) := by
    rw [Submodule.mem_iInf]
    intro n
    rw [smul_eq_mul,Ideal.mul_top]
    cases n with
    | zero => simp
    | succ n => exact euler_ideal m T hm ht I hi hs n hx
  obtain ⟨r,hr⟩ := (m.mem_iInf_smul_pow_eq_bot_iff x).mp hx'
  have he : (1-r.val)*x ∈ p := by
    rw [smul_eq_mul] at hr
    rw [sub_mul,one_mul,hr,sub_self]
    exact p.zero_mem
  exact (hp.mem_or_mem he).resolve_left fun hr ↦
    hm' (m.eq_top_iff_one.mpr ((m.sub_mem_iff_left r.property).mp (h hr)))

end Langlands.HarishChandra.Orbit
