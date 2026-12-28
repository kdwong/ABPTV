import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.SequenceCoefficients

/-! # Compact equivariance after applying a linear functional -/

noncomputable section

open Langlands.RealCoveringGroups Module Representation

namespace Langlands.HarishChandra.Formal

variable {K V W : Type*} [Group K] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {τ : Representation ℂ K W} {G : ComplexAffineGroup K}
  (hr : G.IsReductive) (hv : G.IsRational ρ) (ha : G.FiniteMultiplicities τ)
  (F : ℕ → IntertwiningMap ρ τ)

include hr hv ha

/-- Applying an algebraic linear functional to the sequence of matrix
coefficients defines a compact intertwiner.

Blueprint: harish_chandra.sequence_operator
-/
theorem sequence_operator (φ : Dual ℂ (ℕ → ℂ)) :
    ∃ T : IntertwiningMap ρ τ, ∀ v (f : Dual ℂ W), f (T v) = φ (fun n ↦ f (F n v)) := by
  choose t ht using evaluate_sequence hr hv ha F φ
  have ext (v w : W) (h : ∀ f : Dual ℂ W, f v = f w) : v = w := by
    apply sub_eq_zero.mp
    exact (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
      (fun f ↦ by rw [map_sub,h,sub_self])
  let A : V →ₗ[ℂ] W :=
    { toFun := t
      map_add' := fun v w ↦ ext _ _ fun f ↦ by
        rw [ht,map_add f,ht,ht,← map_add φ]
        simp only [map_add,Pi.add_def]
      map_smul' := fun c v ↦ ext _ _ fun f ↦ by
        rw [RingHom.id_apply,ht,map_smul f,ht,← map_smul φ]
        simp only [map_smul,Pi.smul_def] }
  refine ⟨⟨A,fun k ↦ LinearMap.ext fun v ↦ ext _ _ (fun f ↦ ?_)⟩,ht⟩
  change f (t (ρ k v)) = f (τ k (t v))
  rw [ht,← LinearMap.comp_apply f (τ k),ht]
  simp only [LinearMap.comp_apply,IntertwiningMap.isIntertwining]

end Langlands.HarishChandra.Formal
