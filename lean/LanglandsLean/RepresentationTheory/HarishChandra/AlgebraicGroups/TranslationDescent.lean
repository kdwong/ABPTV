import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.TranslateDenominator
import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.TangentIdeal

/-! # Descent by translation and the tangent criterion -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Orbit

variable {K : Type*} [Group K] {G : ComplexAffineGroup K}
  {A : Subalgebra ℂ (K → ℂ)} (ha : ∀ f ∈ A, G.Regular f)
  (hs : ∀ a : A, ∀ k, (fun x ↦ a.val (x*k)) ∈ A)

include ha hs

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- Translation of denominators removes them when the infinitesimal action
spans the tangent space at each point of the affine closure.

Blueprint: harish_chandra.translation_descent
-/
theorem translation_descent [Algebra.FiniteType ℂ A] [Module.Finite ℂ G.Lie]
    (ht : ∀ D : G.Lie →ₗ[ℂ] Module.End ℂ A,
      (∀ Z (a : A) k, ∃ b, (∀ h, G.point h b = a.val (k*h)) ∧ G.tangent Z b = (D Z a).val k) →
      (∀ Z a b, D Z (a*b) = D Z a * b + a * D Z b) →
      ∀ u : A →ₐ[ℂ] ℂ, ∀ a ∈ RingHom.ker u, (∀ Z, u (D Z a) = 0) → a ∈ RingHom.ker u ^ 2)
    {f : K → ℂ} (hf : G.Regular f)
    (he : ∀ x y : K, (∀ a ∈ A, a x = a y) → f x = f y) : f ∈ A := by
  classical
  let I : Ideal A :=
    { carrier := {d | ∀ k, d.val * (fun x ↦ f (x*k)) ∈ A}
      zero_mem' := fun k ↦ by rw [Subalgebra.coe_zero,zero_mul]; exact A.zero_mem
      add_mem' := fun {a b} ha hb k ↦ by
        rw [Subalgebra.coe_add,add_mul]
        exact A.add_mem (ha k) (hb k)
      smul_mem' := fun c d hd k ↦ by
        rw [smul_eq_mul,Subalgebra.coe_mul,mul_assoc]
        exact A.mul_mem c.property (hd k) }
  have hi (a : A) (h : a ∈ I) (k : K) : (⟨_,hs a k⟩ : A) ∈ I := by
    intro g
    have h' : a.val * (fun x ↦ f (x*(k⁻¹*g))) ∈ A := h _
    have hv := hs ⟨_,h'⟩ k
    simp only [Pi.mul_apply,mul_assoc,mul_inv_cancel_left] at hv
    exact hv
  by_contra h
  have hn : I ≠ ⊤ := by
    intro hh
    have ho : (1 : A) ∈ I := hh.symm ▸ Submodule.mem_top
    exact h (by simpa only [Subalgebra.coe_one,one_mul,mul_one] using ho 1)
  obtain ⟨m,hm,hI⟩ := Ideal.exists_le_maximal I hn
  obtain ⟨p,hp,hpm⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A)) (J := m) bot_le
  have := hp.isPrime
  have hx (x y : K) (hxy : ∀ a ∈ A, a x = a y) (k : K) : f (x*k) = f (y*k) :=
    he _ _ fun a ha ↦ hxy _ (hs ⟨a,ha⟩ k)
  obtain ⟨d,hd,hd'⟩ := translate_denominator ha hp hf hx
  obtain ⟨D,hD,hder,hstab⟩ := translation_differential ha hs
  obtain ⟨u,hu⟩ := maximal_point ℂ m
  have hu' : RingHom.ker u = m := by ext a; exact hu a
  let e := Module.finBasis ℂ G.Lie
  have h₀ (a : A) (ha : a ∈ RingHom.ker u) (hz : ∀ i, u (D (e i) a) = 0) :
      a ∈ RingHom.ker u ^ 2 := by
    apply ht D hD hder u a ha
    intro Z
    rw [← e.sum_repr Z,map_sum,LinearMap.sum_apply,map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [map_smul,LinearMap.smul_apply,map_smul,hz,smul_zero]
  have := Algebra.FiniteType.isNoetherianRing ℂ A
  have H := tangent_ideal u (fun i ↦ D (e i)) h₀ (fun i ↦ hder (e i)) I
    (hu'.symm ▸ hI) (fun i ↦ hstab I hi (e i)) p (hu'.symm ▸ hpm)
  exact hd (H hd')

end Langlands.HarishChandra.Orbit
