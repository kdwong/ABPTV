import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.NilradicalHalfSum
import Mathlib.LinearAlgebra.Trace

/-! # The real half trace in a homogeneous spanning family -/

noncomputable section

open Module LieAlgebra

namespace Langlands.HarishChandra.Parabolic

variable {X l : Type*} [AddCommGroup X] [Module ℝ X] [LieRing l] [LieAlgebra ℂ l]

set_option maxHeartbeats 1250000 in
/-- The real trace weight is uniquely determined by any homogeneous spanning
set, including an empty family for the zero radical.

Blueprint: harish_chandra.half_sum_exists
-/
theorem exists_unique_half_sum [Module.Finite ℂ l] {N U : Set l}
    (Z : Dual ℝ X → l) (h : Submodule.span ℂ U = Submodule.span ℂ N)
    (hu : ∀ v ∈ U, ∃ γ : X, ∀ y, ⁅Z y,v⁆ = (y γ : ℂ) • v) :
    ∃! ρ, IsNilradicalHalfSum N Z ρ := by
  classical
  let V := Submodule.span ℂ N
  let T := {v : V | ∃ γ : X, ∀ y, ⁅Z y,v.val⁆ = (y γ : ℂ) • v.val}
  have hg : Submodule.span ℂ T = ⊤ := by
    have hv : V ≤ Submodule.map V.subtype (Submodule.span ℂ T) := by
      refine h.ge.trans (Submodule.span_le.mpr fun v hv ↦ ?_)
      have hV : v ∈ V := h.le (Submodule.subset_span hv)
      exact ⟨⟨v,hV⟩,Submodule.subset_span (show (⟨v,hV⟩ : V) ∈ T from hu v hv),rfl⟩
    refine top_unique fun v _ ↦ ?_
    obtain ⟨w,hw,he⟩ := hv v.property
    exact (show w = v from Subtype.ext he) ▸ hw
  obtain ⟨S,hS,hs,hi⟩ := exists_linearIndependent ℂ T
  have ht : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : S → V)) := by
    rw [Subtype.range_coe,hs,hg]
  let d : Basis S ℂ V := Basis.mk hi ht
  let _ := FiniteDimensional.fintypeBasisIndex d
  have hd (i : S) : ∃ γ : X, ∀ y, ⁅Z y,(d i).val⁆ = (y γ : ℂ) • (d i).val := by
    have : d i ∈ T := by
      unfold d
      rw [Basis.mk_apply]
      exact hS i.property
    exact this
  choose γ hγ using hd
  let ρ := (1/2 : ℝ) • ∑ i, γ i
  have hr : IsNilradicalHalfSum N Z ρ := by
    intro y
    have hc : V ≤ V.comap (ad ℂ l (Z y)) := by
      refine h.ge.trans (Submodule.span_le.mpr fun v hv ↦ ?_)
      obtain ⟨γ,he⟩ := hu v hv
      change ⁅Z y,v⁆ ∈ V
      rw [he]
      exact V.smul_mem _ (h.le (Submodule.subset_span hv))
    let A : End ℂ V := (ad ℂ l (Z y)).restrict (p := V) (fun v hv ↦
      show (ad ℂ l (Z y)) v ∈ V from hc hv)
    have ha (i) : A (d i) = (y (γ i) : ℂ) • d i := Subtype.ext (hγ i y)
    refine ⟨A,fun _ ↦ rfl,?_⟩
    have tr : LinearMap.trace ℂ V A = ∑ i, (y (γ i) : ℂ) := by
      rw [LinearMap.trace_eq_matrix_trace ℂ d,Matrix.trace]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.diag_apply,LinearMap.toMatrix_apply,ha,map_smul,Basis.repr_self,
        Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one]
    change (1/2 : ℂ) * LinearMap.trace ℂ V A = _
    rw [tr]
    simp [ρ,map_sum]
  refine ⟨ρ,hr,fun r hur ↦ ?_⟩
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℝ _).mp fun y ↦ ?_)
  obtain ⟨A,ha,hA⟩ := hur y
  obtain ⟨B,hb,hB⟩ := hr y
  have he : A = B := LinearMap.ext fun v ↦ Subtype.ext ((ha v).trans (hb v).symm)
  rw [map_sub,sub_eq_zero]
  exact Complex.ofReal_injective (hA.symm.trans (he.symm ▸ hB))

end Langlands.HarishChandra.Parabolic
