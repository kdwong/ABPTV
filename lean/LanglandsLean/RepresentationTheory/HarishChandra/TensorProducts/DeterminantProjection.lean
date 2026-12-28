import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.DeterminantTrace
import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.AlternatingTrace

/-! # A common matrix on an invariant summand and on the corresponding quotient -/

noncomputable section

open Module Langlands.RealCoveringGroups
open scoped TensorProduct

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {n : ℕ}


variable {I : Type*} [Fintype I] [DecidableEq I]
  {p : V →ₗ[ℂ] I → ℂ} {f : I → V}
  (hp : ∀ i j, p (f i) j = if i = j then 1 else 0)

include hp

/-- Reconstruct a vector in the given summand from its coordinates.

Blueprint: harish_chandra.determinant_projection
-/
theorem projected_coordinates (x : V) :
    p (∑ i, p x i • f i) = p x ∧
    (x ∈ Submodule.span ℂ (Set.range f) → x = ∑ i, p x i • f i) := by
  constructor
  · ext i
    simp [map_sum,Finset.sum_apply,hp]
  intro hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    simp [hp]
  | zero => simp
  | add x y _ _ ex ey =>
    simp only [map_add,Pi.add_apply,add_smul,Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) ex ey
  | smul a x _ ex =>
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,← smul_smul,← Finset.smul_sum]
    exact congrArg (a • ·) ex

/-- Matrix of an endomorphism on a quotient by an invariant kernel.

Blueprint: harish_chandra.determinant_projection
-/
theorem projected_matrix {A : End ℂ V} (h : ∀ x, p x = 0 → p (A x) = 0) (x : V) (i : I) :
    p (A x) i = ∑ j, p (A (f j)) i * p x j := by
  have hz := h (x - ∑ j, p x j • f j)
    (by rw [map_sub,(projected_coordinates hp x).1,sub_self])
  rw [map_sub,map_sub,sub_eq_zero] at hz
  rw [hz,map_sum,map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

/-- Matrix of an endomorphism on the invariant summand.

Blueprint: harish_chandra.determinant_projection
-/
theorem projected_subspace {A : End ℂ V}
    (h : ∀ i, A (f i) ∈ Submodule.span ℂ (Set.range f)) (i : I) :
    A (f i) = ∑ j, p (A (f i)) j • f j :=
  (projected_coordinates hp _).2 (h i)

/-- An operator of nonzero degree has zero diagonal entries.

Blueprint: harish_chandra.determinant_projection
-/
theorem projected_zero_diagonal {A B : End ℂ V}
    (h : ∀ x, p x = 0 → p (B x) = 0) {b : I → ℂ} (hf : ∀ j, B (f j) = b j • f j)
    {t : ℂ} (ht : t ≠ 0) (hc : ∀ v, B (A v) - A (B v) = t • A v) (i : I) :
    p (A (f i)) i = 0 := by
  have hb (x : V) : p (B x) i = b i * p x i := by
    rw [projected_matrix hp h]
    simp [hf,hp]
  have he := congrFun (congrArg p (hc (f i))) i
  rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,hb,hf,map_smul,map_smul,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,sub_self] at he
  exact (mul_eq_zero.mp he.symm).resolve_left ht

end Langlands.HarishChandra
