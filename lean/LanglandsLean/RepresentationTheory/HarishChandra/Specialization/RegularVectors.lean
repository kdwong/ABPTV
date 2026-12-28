import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularValues
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Finiteness.Lattice

/-! # Specialization on finite-dimensional spans -/

noncomputable section

open Module

namespace Langlands.HarishChandra

variable {Ω V : Type*} [AddCommGroup V] [Module ℂ V] {R : Subalgebra ℂ (Ω → ℂ)}
  {S : Set Ω} {x : Ω}

/-- Finite coordinates for a family and one prescribed vector.

Blueprint: harish_chandra.regular_vectors
-/
theorem finite_expansion (v : Ω → V)
    (h : ∃ U : Submodule ℂ V, Module.Finite ℂ U ∧ ∀ z, v z ∈ U) (w : V) :
    ∃ (n : ℕ) (e : Fin n → V) (l : Fin n → Dual ℂ V),
      (∀ z, v z = ∑ i, l i (v z) • e i) ∧ w = ∑ i, l i w • e i := by
  obtain ⟨U, hU, hu⟩ := h
  let W := U ⊔ Submodule.span ℂ {w}
  have : Module.Finite ℂ W := by unfold W; infer_instance
  let b := finBasis ℂ W
  obtain ⟨p, hp⟩ := W.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  have he (a : V) (ha : a ∈ W) :
      a = ∑ i, (b.coord i).comp p a • (b i).val := by
    have hx : W.subtype (p a) = a := congrArg Subtype.val
      (LinearMap.congr_fun hp (⟨a, ha⟩ : W))
    have ht := congrArg W.subtype (b.sum_repr (p a))
    rw [map_sum, hx] at ht
    simp only [map_smul] at ht
    exact ht.symm
  exact ⟨_, fun i ↦ (b i).val, fun i ↦ (b.coord i).comp p,
    fun z ↦ he _ (Submodule.mem_sup_left (hu z)),
    he _ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))⟩

/-- A pairing of polynomial families is polynomial provided the vector
family lies in a finite-dimensional space.

Blueprint: harish_chandra.regular_vectors
-/
theorem polynomial_pairing (v : Ω → V) (f : Ω → Dual ℂ V)
    (h : ∃ U : Submodule ℂ V, Module.Finite ℂ U ∧ ∀ z, v z ∈ U)
    (hv : ∀ l : Dual ℂ V, (fun z ↦ l (v z)) ∈ R)
    (hf : ∀ w, (fun z ↦ f z w) ∈ R) :
    (fun z ↦ f z (v z)) ∈ R := by
  obtain ⟨n, e, l, he, _⟩ := finite_expansion v h 0
  have eq : (fun z ↦ f z (v z)) =
      ∑ i, (fun z ↦ l i (v z)) * (fun z ↦ f z (e i)) := by
    funext z
    simp only [Finset.sum_apply, Pi.mul_apply]
    exact (congrArg (f z) (he z)).trans (by simp only [map_sum, map_smul, smul_eq_mul])
  rw [eq]
  exact R.sum_mem fun i _ ↦ R.mul_mem (hv (l i)) (hf (e i))

/-- Regular values of vectors and covectors give the regular value of
their pairing under the same finite-span hypothesis.

Blueprint: harish_chandra.regular_vectors
-/
theorem regular_pairing (v : Ω → V) (f : Ω → Dual ℂ V) (a : V) (b : Dual ℂ V)
    (h : ∃ U : Submodule ℂ V, Module.Finite ℂ U ∧ ∀ z, v z ∈ U)
    (hv : ∀ l : Dual ℂ V, HasRegularValue R S x (fun z ↦ l (v z)) (l a))
    (hf : ∀ w, HasRegularValue R S x (fun z ↦ f z w) (b w)) :
    HasRegularValue R S x (fun z ↦ f z (v z)) (b a) := by
  obtain ⟨n, e, l, he, ha⟩ := finite_expansion v h a
  have hz := HasRegularValue.sum Finset.univ (fun i z ↦ l i (v z) * f z (e i))
    (fun i ↦ l i a * b (e i)) (fun i _ ↦ (hv (l i)).mul (hf (e i)))
  have he' : b a = ∑ i, l i a * b (e i) :=
    (congrArg b ha).trans (by simp only [map_sum, map_smul, smul_eq_mul])
  rw [he']
  exact hz.congr fun z _ ↦ ((congrArg (f z) (he z)).trans
    (by simp only [map_sum, map_smul, smul_eq_mul])).symm

/-- If the scalar regular values exist individually they can be
represented simultaneously by a single vector.

Blueprint: harish_chandra.regular_vectors
-/
theorem regular_vector (v : Ω → V)
    (h : ∃ U : Submodule ℂ V, Module.Finite ℂ U ∧ ∀ z, v z ∈ U)
    (hv : ∀ l : Dual ℂ V, ∃ c, HasRegularValue R S x (fun z ↦ l (v z)) c) :
    ∃ a : V, ∀ l : Dual ℂ V, HasRegularValue R S x (fun z ↦ l (v z)) (l a) := by
  obtain ⟨n, e, l, he, _⟩ := finite_expansion v h 0
  choose c hc using fun i ↦ hv (l i)
  refine ⟨∑ i, c i • e i, fun g ↦ ?_⟩
  simp only [map_sum, map_smul, smul_eq_mul]
  have hz := HasRegularValue.sum Finset.univ (fun i z ↦ l i (v z) * g (e i))
    (fun i ↦ c i * g (e i)) (fun i _ ↦ (hc i).mul (HasRegularValue.const _))
  exact hz.congr fun z _ ↦ ((congrArg g (he z)).trans
    (by simp only [map_sum, map_smul, smul_eq_mul])).symm

end Langlands.HarishChandra
