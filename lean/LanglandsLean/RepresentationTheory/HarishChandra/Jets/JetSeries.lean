import LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetPrimitive

/-! # A formal solution of the nilradical equations -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jet

variable {ι L U : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup U] [Module ℂ U] {S T : L →ₗ[ℂ] End ℂ U}
  {q : U} {B : L →ₗ[ℂ] Dual ℂ L}
  [Fintype ι] {e z : ι → L}
  (h : IsAffineAction S T q B) (b : IsDualPair B e z)

/-- Coefficients of the solution at the inverse parameter.

Blueprint: harish_chandra.jet_series
-/
def coefficient (S T : L →ₗ[ℂ] End ℂ U) (e z : ι → L) (q : U) : ℕ → U
  | 0 => q
  | n+1 => primitive S T e z (2*n+2) (-S.flip (coefficient S T e z q n))

include h b

private theorem coefficient_spec (n : ℕ) :
    coefficient S T e z q n ∈ order S q (2*n+1) ∧
    ∀ X, T X (coefficient S T e z q (n+1)) = -S X (coefficient S T e z q n) := by
  have aux (m : ℕ) {u w : U} (hu : u ∈ order S q (m+1)) (hw : ∀ X, T X u = -S X w) :
      primitive S T e z (m+2) (-S.flip u) ∈ order S q (m+3) ∧
      ∀ X, T X (primitive S T e z (m+2) (-S.flip u)) = -S X u := by
    apply h.primitive_spec b (m+2) (-S.flip u)
    · intro X Y
      change T X (-S Y u) = T Y (-S X u)
      rw [map_neg,map_neg,neg_inj,← sub_eq_zero,h.mixed,hw,hw,hw,map_neg,map_neg]
      rw [neg_sub_neg,h.bracket,sub_self]
    · exact fun X ↦ Submodule.neg_mem _ (apply_mem S q X hu)
  suffices ∀ k, coefficient S T e z q k ∈ order S q (2*k+1) ∧
      ∃ w, ∀ X, T X (coefficient S T e z q k) = -S X w by
    obtain ⟨hu,w,hw⟩ := this n
    exact ⟨hu,(aux (2*n) hu hw).2⟩
  intro k
  induction k with
  | zero =>
    exact ⟨mem_order S q 0,0,fun X ↦ by rw [coefficient,h.initial,map_zero,neg_zero]⟩
  | succ k ih =>
    obtain ⟨hu,w,hw⟩ := ih
    obtain ⟨ha,he⟩ := aux (2*k) hu hw
    rw [Nat.mul_succ]
    exact ⟨ha,_,he⟩

/-- The coefficient of index $n$ has order at most $2n$.

Blueprint: harish_chandra.jet_series
-/
theorem IsAffineAction.coefficient_mem (n : ℕ) :
    coefficient S T e z q n ∈ order S q (2*n+1) :=
  (coefficient_spec h b n).1

/-- Vanishing after application of the affine nilradical action.

Blueprint: harish_chandra.jet_series
-/
theorem IsAffineAction.coefficient_eq (n : ℕ) (X : L) :
    T X (coefficient S T e z q (n+1)) = -S X (coefficient S T e z q n) :=
  (coefficient_spec h b n).2 X

end Langlands.HarishChandra.Jet
