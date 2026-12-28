import LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetAction

/-! # Euler's identity on derivatives of fixed order -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jet

variable {ι L U : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup U] [Module ℂ U] {S T : L →ₗ[ℂ] End ℂ U}
  {q : U} {B : L →ₗ[ℂ] Dual ℂ L}
  [Fintype ι] {e z : ι → L}
  (h : IsAffineAction S T q B) (b : IsDualPair B e z)

/-- The Euler operator for a pair of dual families.

Blueprint: harish_chandra.jet_euler
-/
def euler (S T : L →ₗ[ℂ] End ℂ U) (e z : ι → L) : End ℂ U :=
  ∑ i, S (z i) * T (e i)

/-- Evaluation of the Euler operator.

Blueprint: harish_chandra.jet_euler
-/
theorem euler_apply (u : U) : euler S T e z u = ∑ i, S (z i) (T (e i) u) := by
  simp only [euler,LinearMap.sum_apply,End.mul_apply]

include h b

private theorem euler_derivative (Y : L) {m : ℕ} {u : U} (hu : u ∈ order S q (m+1)) :
    euler S T e z (S Y u) - S Y (euler S T e z u) - S Y u ∈ order S q (m+1) := by
  have hb : ∑ i, B Y (e i) • S (z i) u = S Y u := by
    simpa only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply] using
      congrArg (fun X ↦ S X u) (b.right Y)
  conv_rhs => rhs; rw [← hb]
  rw [euler_apply,euler_apply,map_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro i _
  have h₁ := apply_mem S q (z i) (h.graded (e i) Y m u hu)
  have h₂ := apply_mem S q ⁅z i,Y⁆ (h.lower (e i) m u hu)
  simp only [map_sub,map_smul] at h₁
  have he := h.bracket (z i) Y (T (e i) u)
  rw [show S Y (S (z i) (T (e i) u)) =
    S (z i) (S Y (T (e i) u)) + S ⁅z i,Y⁆ (T (e i) u) by
    rw [← neg_neg (S ⁅z i,Y⁆ (T (e i) u)),← he]; abel]
  rw [sub_add_eq_sub_sub,sub_right_comm]
  exact Submodule.sub_mem _ h₁ h₂

/-- The Euler operator has eigenvalue the order on each graded space.

Blueprint: harish_chandra.jet_euler
-/
theorem IsAffineAction.euler_order (m : ℕ) :
    ∀ u ∈ order S q (m+1), euler S T e z u - (m : ℂ) • u ∈ order S q m := by
  have hq : euler S T e z q = 0 := by simp only [euler_apply,h.initial,map_zero,Finset.sum_const_zero]
  induction m with
  | zero =>
    apply (show order S q 1 ≤ (order S q 0).comap (euler S T e z - (↑(0:ℕ) : ℂ) • 1) from ?_)
    apply order_le
    · simp only [Submodule.mem_comap,hq,Nat.cast_zero,zero_smul,sub_zero,Submodule.zero_mem]
    · intro X u hu
      obtain rfl : u = 0 := hu
      rw [map_zero]
      exact Submodule.zero_mem _
  | succ m ih =>
    apply (show order S q (m+2) ≤
      (order S q (m+1)).comap (euler S T e z - (↑(m+1) : ℂ) • 1) from ?_)
    apply order_le
    · rw [Submodule.mem_comap,LinearMap.sub_apply,LinearMap.smul_apply,End.one_apply,hq,zero_sub]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (mem_order _ _ _))
    · intro X u hu
      rw [Submodule.mem_comap,LinearMap.sub_apply,LinearMap.smul_apply,End.one_apply,
        Nat.cast_succ,add_smul,one_smul]
      have hu' := apply_mem S q X (ih _ hu)
      rw [map_sub,map_smul] at hu'
      have he := euler_derivative h b X hu
      convert Submodule.add_mem _ he hu' using 1
      abel

/-- One correction lowers the order of a compatible system.

Blueprint: harish_chandra.jet_euler
-/
theorem IsAffineAction.correction (v : L →ₗ[ℂ] U)
    (hc : ∀ X Y, T X (v Y) = T Y (v X))
    {m : ℕ} (hv : ∀ X, v X ∈ order S q (m+1)) (X : L) :
    ((m:ℂ)+1) • v X - T X (contraction S e z v) ∈ order S q m := by
  have hb : ∑ i, B (z i) X • v (e i) = v X := by
    simpa only [map_sum,map_smul] using congrArg v (b.left X)
  have he : T X (contraction S e z v) - euler S T e z (v X) - v X ∈ order S q m := by
    unfold contraction
    rw [map_sum,euler_apply]
    have hd := Submodule.sum_mem (order S q m) (t := Finset.univ)
      (fun i _ ↦ h.graded X (z i) m _ (hv (e i)))
    simp only [Finset.sum_sub_distrib,hc X,hb] at hd
    exact hd
  have hf := h.euler_order b m _ (hv X)
  rw [add_smul,one_smul]
  convert Submodule.neg_mem _ (Submodule.add_mem _ he hf) using 1
  abel

end Langlands.HarishChandra.Jet
