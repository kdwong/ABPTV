import LanglandsLean.RepresentationTheory.HarishChandra.Jets.EulerDerivation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.StdBasis

/-! # Vector fields spanning the tangent space -/

noncomputable section

namespace Langlands.HarishChandra.Orbit

variable {ι A : Type*} [Fintype ι] [CommRing A] [Algebra ℂ A]
    (u : A →ₐ[ℂ] ℂ) (D : ι → Module.End ℂ A)
    (ht : ∀ x ∈ RingHom.ker u, (∀ i, u (D i x) = 0) → x ∈ RingHom.ker u ^ 2)

include ht

set_option backward.isDefEq.respectTransparency false in
/-- Coefficients of a derivation inducing the identity on the cotangent space.

Blueprint: harish_chandra.tangent_ideal
-/
theorem tangent_coefficients :
    ∃ b : ι → A, (∀ i, b i ∈ RingHom.ker u) ∧
      ∀ x ∈ RingHom.ker u, ∑ i, b i * D i x - x ∈ RingHom.ker u ^ 2 := by
  classical
  let m := RingHom.ker u
  let S := m.restrictScalars ℂ
  let q : A →ₗ[ℂ] (ι → ℂ) := LinearMap.pi (fun i ↦ u.toLinearMap.comp (D i))
  let w := q.comp S.subtype
  let U := LinearMap.range w
  obtain ⟨r,hr⟩ := w.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩))
  obtain ⟨p,hp⟩ := U.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  let s := S.subtype.comp (r.comp p)
  have hs (x : A) (hx : x ∈ m) : q (s (q x)) = q x := by
    let y : S := ⟨x,hx⟩
    change w (r (p (U.subtype (w.rangeRestrict y)))) = w y
    have hh : p (U.subtype (w.rangeRestrict y)) = w.rangeRestrict y :=
      LinearMap.congr_fun hp _
    rw [hh]
    exact congrArg U.subtype (LinearMap.congr_fun hr (w.rangeRestrict y))
  let e := Pi.basisFun ℂ ι
  let b := fun i ↦ s (e i)
  have hb (i) : b i ∈ m := (r (p (e i))).property
  refine ⟨b,hb,fun x hx ↦ ?_⟩
  have he : s (q x) - x ∈ m ^ 2 := by
    refine ht _ (m.sub_mem (r (p (q x))).property hx) ?_
    intro i
    exact congrFun ((map_sub q _ _).trans (sub_eq_zero.mpr (hs x hx))) i
  have he' : s (q x) = ∑ i, b i * algebraMap ℂ A (u (D i x)) := by
    have h := congrArg s (e.sum_repr (q x))
    rw [map_sum] at h
    refine h.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_smul,Algebra.smul_def,mul_comm]
    rfl
  rw [he'] at he
  have hz : (∑ i, b i * D i x) - (∑ i, b i * algebraMap ℂ A (u (D i x))) ∈ m ^ 2 := by
    rw [← Finset.sum_sub_distrib,pow_two]
    refine Ideal.sum_mem _ fun i _ ↦ ?_
    rw [← mul_sub]
    refine Ideal.mul_mem_mul (hb i) ?_
    change u (D i x - algebraMap ℂ A (u (D i x))) = 0
    rw [map_sub,u.commutes,Algebra.algebraMap_self_apply,sub_self]
  have h := (m ^ 2 : Ideal A).add_mem hz he
  rw [sub_add_sub_cancel] at h
  exact h

/-- An ideal stable under spanning vector fields vanishes on every
component through a point of its zero locus.

Blueprint: harish_chandra.tangent_ideal
-/
theorem tangent_ideal [IsNoetherianRing A]
    (hd : ∀ i x y, D i (x*y) = D i x * y + x * D i y)
    (I : Ideal A) (hi : I ≤ RingHom.ker u) (h : ∀ i x, x ∈ I → D i x ∈ I)
    (p : Ideal A) [p.IsPrime] (hp : p ≤ RingHom.ker u) : I ≤ p := by
  obtain ⟨b,hb,he⟩ := tangent_coefficients u D ht
  let T : Module.End ℂ A := ∑ i, (Algebra.lmul ℂ A (b i)).comp (D i)
  have hT (x) : T x = ∑ i, b i * D i x := by
    unfold T
    rw [LinearMap.sum_apply]
    rfl
  refine euler_contradiction (RingHom.ker u) T ?_ (fun x hx ↦ by rw [hT]; exact he x hx)
    I hi ?_ (RingHom.ker_ne_top u) p hp
  · intro x y
    simp only [hT,hd,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · intro x hx
    rw [hT]
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_mul (hb i) (h i x hx)

end Langlands.HarishChandra.Orbit
