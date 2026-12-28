import LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairConjugation

/-! # Conjugate Lie subalgebras in an algebraic pair -/

noncomputable section

open Langlands.RealCoveringGroups Module

namespace Langlands.HarishChandra

variable {K g p q : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]

/-- Restrict an inner automorphism to two embedded Lie subalgebras.

Blueprint: harish_chandra.conjugate_embeddings
-/
theorem conjugate_embeddings (P : HarishChandraPair K g)
    (i : p →ₗ⁅ℂ⁆ g) (j : q →ₗ⁅ℂ⁆ g) (hi : Function.Injective i) (hj : Function.Injective j)
    (k : K) (h : ∀ X, ∃ Y, P.adjoint k (i X) = j Y)
    (h' : ∀ Y, ∃ X, P.adjoint k⁻¹ (j Y) = i X) :
    ∃ u : p ≃ₗ⁅ℂ⁆ q, ∀ X, P.adjoint k (i X) = j (u X) := by
  choose f hf using h
  choose t ht using h'
  have hl (X) : t (f X) = X := by
    apply hi
    rw [← ht,← hf,← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply]
  have hr (Y) : f (t Y) = Y := by
    apply hj
    rw [← hf,← ht,← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply]
  let u : p ≃ₗ⁅ℂ⁆ q :=
    { toFun := f
      invFun := t
      left_inv := hl
      right_inv := hr
      map_add' := fun X Y ↦ hj (by rw [← hf,map_add,map_add,map_add,← hf,← hf])
      map_smul' := fun c X ↦ hj (by rw [← hf,map_smul,map_smul,map_smul,← hf]; rfl)
      map_lie' := fun {X Y} ↦ hj (by rw [← hf,i.map_lie,P.map_lie,j.map_lie,← hf,← hf]) }
  exact ⟨u,hf⟩

end Langlands.HarishChandra
