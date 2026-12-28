import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPolynomial
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # The last coefficient in a Taylor quotient -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {V W J : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup J] [Module ℂ J] {T B : End ℂ W}

/-- A commuting endomorphism commutes with powers of the parameter.

Blueprint: harish_chandra.top_coefficient
-/
theorem parameter_power (h : ∀ w, T (B w) = B (T w)) (m : ℕ) (w : W) :
    (T ^ m) (B w) = B ((T ^ m) w) := by
  exact LinearMap.congr_fun (Commute.pow_left (show Commute T B from LinearMap.ext h) m).eq w

/-- The subspaces defining the quotients are invariant.

Blueprint: harish_chandra.top_coefficient
-/
theorem parameter_stable (h : ∀ w, T (B w) = B (T w)) (m : ℕ) :
    LinearMap.range (T ^ m) ≤ (LinearMap.range (T ^ m)).comap B := by
  rintro _ ⟨w,rfl⟩
  exact ⟨_,parameter_power h m w⟩

/-- Identify the last nonzero term with the fibre, equivariantly.

Blueprint: harish_chandra.top_coefficient
-/
theorem top_coefficient (hT : Function.Injective T) (e : W →ₗ[ℂ] V)
    (he : Function.Surjective e) (h₀ : ∀ w, e w = 0 ↔ ∃ y, T y = w)
    (m : ℕ) (p : W →ₗ[ℂ] J) (hp : ∀ w, p w = 0 ↔ ∃ y, (T ^ (m+1)) y = w) :
    ∃ i : V →ₗ[ℂ] J, Function.Injective i ∧ (∀ w, i (e w) = p ((T ^ m) w)) ∧
      (∀ j : V →ₗ[ℂ] J, (∀ w, j (e w) = p ((T ^ m) w)) → j = i) ∧
      ∀ (B : End ℂ W) (A : End ℂ V) (D : End ℂ J),
        (∀ w, T (B w) = B (T w)) → (∀ w, e (B w) = A (e w)) →
        (∀ w, p (B w) = D (p w)) → ∀ v, i (A v) = D (i v) := by
  obtain ⟨s,hs⟩ := e.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr he)
  let i := (p.comp (T ^ m)).comp s
  have hf (x y) (h : e x = e y) : p ((T ^ m) x) = p ((T ^ m) y) := by
    obtain ⟨u,hu⟩ := (h₀ (x-y)).mp (by rw [map_sub,h,sub_self])
    rw [← sub_eq_zero,← map_sub,← map_sub]
    exact (hp _).mpr ⟨u,by rw [pow_succ,End.mul_apply,hu]⟩
  have hι (w) : i (e w) = p ((T ^ m) w) := hf _ _ (LinearMap.congr_fun hs (e w))
  refine ⟨i,(injective_iff_map_eq_zero i).mpr ?_,hι,?_,?_⟩
  · intro v hv
    obtain ⟨w,rfl⟩ := he v
    rw [hι] at hv
    obtain ⟨y,hy⟩ := (hp _).mp hv
    rw [pow_succ,End.mul_apply] at hy
    have hi : Function.Injective ⇑(T ^ m) := by
      intro x y h
      rw [End.pow_apply,End.pow_apply] at h
      exact hT.iterate _ h
    exact (h₀ _).mpr ⟨y,hi hy⟩
  · intro j hj
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨w,rfl⟩ := he v
    rw [hj,hι]
  intro B A D hc ha hd v
  obtain ⟨w,rfl⟩ := he v
  rw [← ha,hι,parameter_power hc,hd,hι]

end Langlands.HarishChandra.Jacquet
