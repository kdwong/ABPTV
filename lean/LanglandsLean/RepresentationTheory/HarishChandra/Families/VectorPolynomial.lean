import LanglandsLean.RepresentationTheory.HarishChandra.Families.ParameterLine
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPolynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Abel

/-! # Evaluation of vector polynomials -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

local notation "PV" => PolynomialModule ℂ V

local notation "ev" => PolynomialModule.eval (R := ℂ) (M := V)

private theorem scalar_coefficients (f : PV) (l : Dual ℂ V) :
    ∃ p : Polynomial ℂ, (∀ z, p.eval z = l (ev z f)) ∧ ∀ n, p.coeff n = l (f.coeff n) := by
  induction f using PolynomialModule.induction_linear with
  | zero => exact ⟨0,by simp,by simp⟩
  | add f g hf hg =>
    obtain ⟨p,hp,hp'⟩ := hf
    obtain ⟨q,hq,hq'⟩ := hg
    exact ⟨p+q,by simp [hp,hq],by simp [hp',hq']⟩
  | single n x =>
    refine ⟨monomial n (l x),fun z ↦ ?_,fun j ↦ ?_⟩
    · rw [eval_monomial,PolynomialModule.eval_single,map_smul,smul_eq_mul,mul_comm]
    · rw [coeff_monomial,PolynomialModule.coeff_single,Finsupp.single_apply]
      split <;> simp_all

/-- Evaluations on any infinite subset of the line determine a vector polynomial.

Blueprint: harish_chandra.vector_polynomial
-/
theorem eval_ext {f g : PV} {D : Set ℂ} (hD : D.Infinite)
    (h : ∀ z ∈ D, ev z f = ev z g) : f = g := by
  apply PolynomialModule.ext
  ext n
  apply sub_eq_zero.mp
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun l ↦ ?_
  obtain ⟨p,hp,hp'⟩ := scalar_coefficients f l
  obtain ⟨q,hq,hq'⟩ := scalar_coefficients g l
  have he := eq_of_infinite_eval_eq p q (hD.mono (fun z hz ↦
    (hp z).trans ((congrArg l (h z hz)).trans (hq z).symm)))
  rw [map_sub,← hp',← hq',he,sub_self]

/-- Multiplication by the parameter acts on each fibre by its value.

Blueprint: harish_chandra.vector_polynomial
-/
theorem eval_parameter (a : ℂ) (f : PV) : ev a (parameter V f) = a • ev a f := by
  change ev a ((X : Polynomial ℂ) • f) = _
  rw [PolynomialModule.eval_smul,eval_X]

/-- The lift of an affine family acts fibrewise.

Blueprint: harish_chandra.vector_polynomial
-/
theorem eval_affineLift {A : ℂ → End ℂ V} (h : ∀ z, A z = A 0 + z • (A 1 - A 0))
    (z : ℂ) (f : PV) : ev z (affineLift A f) = A z (ev z f) := by
  rw [affineLift,LinearMap.add_apply,End.mul_apply,map_add,eval_parameter,
    PolynomialModule.eval_map',PolynomialModule.eval_map',h z]
  rfl

/-- Constants give surjective evaluation.

Blueprint: harish_chandra.vector_polynomial
-/
theorem eval_onto (z : ℂ) : Function.Surjective (ev z) := by
  intro v
  exact ⟨PolynomialModule.single ℂ 0 v,by rw [PolynomialModule.eval_single,pow_zero,one_smul]⟩

/-- Multiplication by the parameter is injective.

Blueprint: harish_chandra.vector_polynomial
-/
theorem parameter_injective : Function.Injective (parameter V) := by
  intro f g h
  refine eval_ext (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))) fun z hz ↦ ?_
  have he := congrArg (ev z) h
  rw [eval_parameter,eval_parameter] at he
  exact smul_right_injective V (show z ≠ 0 from hz.2) he

/-- Division by the monic linear polynomial vanishing at the point.

Blueprint: harish_chandra.vector_polynomial
-/
theorem eval_kernel (a : ℂ) (f : PV) :
    ev a f = 0 ↔ ∃ g, parameter V g - a • g = f := by
  constructor
  · have hd : ∃ g, parameter V g - a • g = f - PolynomialModule.lsingle ℂ 0 (ev a f) := by
      induction f using PolynomialModule.induction_linear with
      | zero => exact ⟨0,by simp⟩
      | add f g hf hg =>
        obtain ⟨p,hp⟩ := hf
        obtain ⟨q,hq⟩ := hg
        refine ⟨p+q,?_⟩
        rw [map_add,smul_add,add_sub_add_comm,hp,hq,map_add,map_add,add_sub_add_comm]
      | single n x =>
        obtain ⟨q,hq⟩ := (dvd_iff_isRoot (a := a) (p := X^n - C (a^n))).mpr
          (by simp [IsRoot.def])
        refine ⟨q • PolynomialModule.single ℂ 0 x,eval_ext Set.infinite_univ fun z _ ↦ ?_⟩
        have he := congrArg (Polynomial.eval z) hq
        simp only [eval_sub,eval_pow,eval_X,eval_C,eval_mul] at he
        rw [map_sub,eval_parameter,map_smul (ev z) a,map_sub,PolynomialModule.eval_lsingle,
          PolynomialModule.eval_smul,PolynomialModule.eval_single,PolynomialModule.eval_single,
          PolynomialModule.eval_single,pow_zero,one_smul,one_smul,← sub_smul,← sub_smul,he,mul_smul]
    intro h
    simpa only [h,map_zero,sub_zero] using hd
  rintro ⟨g,rfl⟩
  rw [map_sub,eval_parameter,map_smul,sub_self]

end Langlands.HarishChandra.Jacquet
