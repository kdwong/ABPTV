import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CayleyCartanRoot

/-!
# A compact root obtained from two noncompact roots

Home node: `unitary_shimura.noncompact_root_sum`.
-/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- A sum root of coroot value two is compact when both summands are noncompact
and the involution fixes the Cartan pointwise.

Blueprint: unitary_shimura.noncompact_root_sum
-/
theorem compact_root_of_sum_of_noncompact_roots
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
    (b : LieSubalgebra ℂ L) [b.IsCartanSubalgebra]
    (θ : L ≃ₗ⁅ℂ⁆ L) (hθ : Function.Involutive θ)
    (hθb : ∀ z : b, θ (z : L) = (z : L))
    (β γ u : b.root)
    (hsum : (u.1 : b →ₗ[ℂ] ℂ) = (β.1 : b →ₗ[ℂ] ℂ) + (γ.1 : b →ₗ[ℂ] ℂ))
    (huβ : u.1 (IsKilling.coroot β.1) = 2)
    (hβ : ∀ y ∈ rootSpace b (β.1 : b → ℂ), θ y = -y)
    (hγ : ∀ y ∈ rootSpace b (γ.1 : b → ℂ), θ y = -y) :
    ∀ y ∈ rootSpace b (u.1 : b → ℂ), θ y = y := by
  obtain ⟨H, e, f, ht, he, hf⟩ :=
    IsKilling.exists_isSl2Triple_of_weight_isNonZero (b.isNonZero_coe_root β)
  have hH : H = ((IsKilling.coroot β.1 : b) : L) :=
    ht.h_eq_coroot (b.isNonZero_coe_root β) he hf
  obtain ⟨y, hy, hy₀⟩ := u.1.exists_ne_zero
  have hEy : ⁅e, y⁆ = 0 := by
    apply eq_zero_of_rootSpace_coroot_value_four b β
      ((β.1 : b →ₗ[ℂ] ℂ) + (u.1 : b →ₗ[ℂ] ℂ))
      ⁅e, y⁆ (lie_mem_genWeightSpace_of_mem_genWeightSpace he hy)
    rw [LinearMap.add_apply]
    change β.1 (IsKilling.coroot β.1) + u.1 (IsKilling.coroot β.1) = 4
    rw [IsKilling.root_apply_coroot (b.isNonZero_coe_root β), huβ]
    norm_num
  have hFy : ⁅f, y⁆ ∈ rootSpace b (γ.1 : b → ℂ) := by
    have h := lie_mem_genWeightSpace_of_mem_genWeightSpace hf hy
    change ⁅f, y⁆ ∈ rootSpace b
      ((-(β.1 : b →ₗ[ℂ] ℂ) + (u.1 : b →ₗ[ℂ] ℂ)) : b → ℂ) at h
    have heq : -(β.1 : b →ₗ[ℂ] ℂ) + (u.1 : b →ₗ[ℂ] ℂ) = γ.1 := by
      rw [hsum]
      abel
    have heqFun : -(β.1 : b → ℂ) + (u.1 : b → ℂ) = (γ.1 : b → ℂ) :=
      congrArg (fun p : b →ₗ[ℂ] ℂ ↦ (p : b → ℂ)) heq
    exact (congrArg (fun p : b → ℂ ↦ ⁅f, y⁆ ∈ rootSpace b p) heqFun).mp h
  have hEFy : ⁅e, ⁅f, y⁆⁆ = (2 : ℂ) • y := by
    rw [leibniz_lie, ht.lie_e_f, hEy, lie_zero, add_zero, hH]
    exact (IsKilling.lie_eq_smul_of_mem_rootSpace hy (IsKilling.coroot β.1)).trans
      (by rw [huβ])
  have hFy₀ : ⁅f, y⁆ ≠ 0 := by
    intro hz
    rw [hz, lie_zero] at hEFy
    exact hy₀ ((smul_eq_zero.mp hEFy.symm).resolve_left (by norm_num))
  have hImag (δ : b.root) : ∀ z : b, ∃ z' : b,
      θ (z : L) = (z' : L) ∧ δ.1 z' = δ.1 z := fun z ↦ ⟨z, hθb z, rfl⟩
  have hθf : θ f = -f :=
    opposite_root_is_noncompact_of_imaginary_noncompact b β θ hθ (hImag β) hβ f hf
  apply imaginary_root_is_compact_of_ne_neg b u θ hθ (hImag u) y hy
  intro hθy
  have hfix : θ ⁅f, y⁆ = ⁅f, y⁆ := by rw [θ.map_lie, hθf, hθy, neg_lie, lie_neg, neg_neg]
  have hneg : θ ⁅f, y⁆ = -⁅f, y⁆ := hγ _ hFy
  have hz : (2 : ℂ) • ⁅f, y⁆ = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (hfix.symm.trans hneg)
  exact hFy₀ ((smul_eq_zero.mp hz).resolve_left (by norm_num))

end Langlands.RealCoveringGroups
