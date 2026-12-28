import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularAtPoint
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.OperatorValue
import LanglandsLean.RepresentationTheory.HarishChandra.Families.SpectralLine

/-! # Simultaneous regularity on a finite-dimensional subspace -/

noncomputable section

open Langlands.RealCoveringGroups Module Representation

namespace Langlands.HarishChandra

section Line

local notation "R" => Algebra.adjoin ℂ (Set.range (fun a : Dual ℂ ℂ ↦ (a : ℂ → ℂ)))

variable {x : ℂ} {S : Set ℂ}

/-- A coefficient nonzero at specialization has only finitely many zeros.

Blueprint: harish_chandra.ordinary_parameters
-/
theorem HasRegularValue.finite_vanishing {f : ℂ → ℂ} {c : ℂ}
    (h : HasRegularValue R S x f c) (hc : c ≠ 0) :
    {z ∈ S | f z = 0}.Finite := by
  obtain ⟨p,_,q,hq,hx,he,hv⟩ := h
  by_contra hh
  apply mul_ne_zero hx hc
  rw [hv]
  exact zero_on_infinite_line hh x q hq fun z hz ↦ by rw [← he z hz.1,hz.2,mul_zero]

end Line

variable {Ω : Type*} {R : Subalgebra ℂ (Ω → ℂ)} {x : Ω} {S : Set Ω}

variable {K V W : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {G : ComplexAffineGroup K}
  {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
  {A : Ω → ρ.IntertwiningMap τ} {T : ρ.IntertwiningMap τ}

private theorem ordinary_vector (h : HasOperatorValue R S x A T)
    (hG : G.IsReductive) (hr : G.IsRational ρ) (ha : G.FiniteMultiplicities τ) (v : V) :
    ∃ d ∈ R, d x ≠ 0 ∧ ∀ y ∈ S, d y ≠ 0 → ∀ f : Dual ℂ W,
      (fun z ↦ f (A z v)) ∈ regularAtPoint R S y := by
  obtain ⟨U,hU,hu⟩ := finite_images hG ha hr v
  obtain ⟨n,e,l,he,_⟩ := finite_expansion (fun z ↦ A z v) ⟨U,hU,fun z ↦ hu (A z)⟩ 0
  choose p hp q hq hne heq _ using fun i ↦ h v (l i)
  refine ⟨∏ i, p i,R.prod_mem fun i _ ↦ hp i,?_,fun y hy hd f ↦ ?_⟩
  · rw [Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hne i
  rw [Finset.prod_apply] at hd
  have hreg (i : Fin n) : (fun z ↦ l i (A z v)) ∈ regularAtPoint R S y :=
    ⟨p i,hp i,q i,hq i,Finset.prod_ne_zero_iff.mp hd i (Finset.mem_univ _),heq i,heq i y hy⟩
  have hh : (fun z ↦ f (A z v)) = ∑ i, f (e i) • (fun z ↦ l i (A z v)) := by
    funext z
    rw [he z,map_sum]
    simp only [Finset.sum_apply,Pi.smul_apply,map_smul,smul_eq_mul,mul_comm]
  rw [hh]
  exact (regularAtPoint R S y).sum_mem fun i _ ↦
    (regularAtPoint R S y).smul_mem (hreg i) (f (e i))

/-- Every coefficient on a fixed finite-dimensional subspace is
regular where a single denominator does not vanish.

Blueprint: harish_chandra.ordinary_parameters
-/
theorem HasOperatorValue.ordinary_parameters (h : HasOperatorValue R S x A T)
    (hG : G.IsReductive) (hr : G.IsRational ρ) (ha : G.FiniteMultiplicities τ)
    (U : Submodule ℂ V) [Module.Finite ℂ U] :
    ∃ d ∈ R, d x ≠ 0 ∧ ∀ y ∈ S, d y ≠ 0 → ∀ v : U, ∀ f : Dual ℂ W,
      (fun z ↦ f (A z v.val)) ∈ regularAtPoint R S y := by
  let b := finBasis ℂ U
  choose D hD hn hreg using fun i ↦ ordinary_vector h hG hr ha (b i).val
  refine ⟨∏ i, D i,R.prod_mem fun i _ ↦ hD i,?_,fun y hy hd v f ↦ ?_⟩
  · rw [Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hn i
  rw [Finset.prod_apply] at hd
  have hh : (fun z ↦ f (A z v.val)) =
      ∑ i, b.repr v i • (fun z ↦ f (A z (b i).val)) := by
    funext z
    have hv := congrArg U.subtype (b.sum_repr v)
    rw [map_sum] at hv
    change f (A z (U.subtype v)) = _
    rw [← hv,map_sum,map_sum]
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,Submodule.subtype_apply]
  rw [hh]
  exact (regularAtPoint R S y).sum_mem fun i _ ↦
    (regularAtPoint R S y).smul_mem
      (hreg i y hy (Finset.prod_ne_zero_iff.mp hd i (Finset.mem_univ _)) f) _

end Langlands.HarishChandra
