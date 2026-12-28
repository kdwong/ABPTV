import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.FiniteStability

/-! # Equality on closed fibres and the tensor square -/

noncomputable section

open scoped TensorProduct

namespace Langlands.HarishChandra.Orbit

variable (k : Type*) [Field k] [IsAlgClosed k] {B : Type*} [CommRing B]
  [Algebra k B] [Algebra.FiniteType k B]

/-- The residue field of any maximal ideal is the ground field.

Blueprint: harish_chandra.affine_fibres
-/
theorem maximal_point (m : Ideal B) [m.IsMaximal] :
    ∃ p : B →ₐ[k] k, ∀ x, p x = 0 ↔ x ∈ m := by
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (B ⧸ m)
  let i : (B ⧸ m) →ₐ[k] k := IsAlgClosed.lift
  refine ⟨i.comp (Ideal.Quotient.mkₐ k m),fun x ↦ ?_⟩
  change i (Ideal.Quotient.mk m x) = 0 ↔ _
  rw [← map_zero i,(show Function.Injective i from i.injective).eq_iff,Ideal.Quotient.eq_zero_iff_mem]

/-- A function vanishing at all points is nilpotent.

Blueprint: harish_chandra.affine_fibres
-/
theorem nilpotent_of_points (x : B) (h : ∀ p : B →ₐ[k] k, p x = 0) :
    IsNilpotent x := by
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  change x ∈ (⊥ : Ideal B).radical
  rw [Ideal.radical_eq_jacobson,Ideal.jacobson,Ideal.mem_sInf]
  rintro m ⟨_,hm⟩
  obtain ⟨p,hp⟩ := maximal_point k m
  exact (hp x).mp (h p)

variable {k}

set_option backward.isDefEq.respectTransparency false in
/-- Equality on all fibres implies equality in the reduced tensor product.

Blueprint: harish_chandra.affine_fibres
-/
theorem nilpotent_difference (A : Subalgebra k B) (x : B)
    (h : ∀ p q : B →ₐ[k] k, (∀ a ∈ A, p a = q a) → p x = q x) :
    IsNilpotent (x ⊗ₜ[A] 1 - 1 ⊗ₜ[A] x) := by
  have := Algebra.FiniteType.of_restrictScalars_finiteType k A B
  have : Algebra.FiniteType k (B ⊗[A] B) :=
    Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  apply nilpotent_of_points k
  intro p
  let i : B →ₐ[A] B ⊗[A] B := Algebra.TensorProduct.includeLeft
  let j : B →ₐ[A] B ⊗[A] B := Algebra.TensorProduct.includeRight
  rw [map_sub,sub_eq_zero]
  apply h (p.comp (i.restrictScalars k)) (p.comp (j.restrictScalars k))
  intro b hb
  change p (i (algebraMap A B ⟨b,hb⟩)) = p (j (algebraMap A B ⟨b,hb⟩))
  rw [i.commutes,j.commutes]

end Langlands.HarishChandra.Orbit
