import LanglandsLean.AlgebraicGroups.RootData.BaseCartanElement

/-!
# Positive Cartan elements for an embedded root space

Home node: root_data.embedded_base_cartan_element.
The actual inclusion of the root span into the original Cartan dual is
retained; it need not be onto. Draft verification is deferred.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Module
open scoped BigOperators

namespace Langlands.RootData

/-- An injectively represented root pairing admits exact integer-height
evaluations at an element of the original finite-dimensional Cartan.

Blueprint: root_data.embedded_base_cartan_element
-/
theorem exists_cartan_element_embedded_root_eq_height
    {J A M N : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing J ℂ M N) (b : P.Base)
    (j : M →ₗ[ℂ] Dual ℂ A) (hj : Function.Injective j) :
    ∃ H₀ : A, (∀ i ∈ b.support, j (P.root i) H₀ = 1) ∧
      (∀ i, j (P.root i) H₀ = (b.height i : ℂ)) ∧
      (∀ i, (j (P.root i) H₀).im = 0 ∧ j (P.root i) H₀ ≠ 0) ∧
      ∀ i, b.IsPos i ↔ 0 < (j (P.root i) H₀).re := by
  classical
  have hli : LinearIndepOn ℂ (fun i ↦ j (P.root i)) (b.support : Set J) :=
    b.linearIndepOn_root.map' j (LinearMap.ker_eq_bot.mpr hj)
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_eq_one hli
  let H₀ := (Module.evalEquiv ℂ A).symm f
  have hsimple (i : J) (hi : i ∈ b.support) : j (P.root i) H₀ = 1 := by
    rw [Module.apply_evalEquiv_symm_apply]
    exact hf i hi
  have hheight (i : J) : j (P.root i) H₀ = (b.height i : ℂ) := by
    obtain ⟨v, _, _, hv⟩ := b.exists_root_eq_sum_int i
    rw [b.height_eq_sum hv, hv, map_sum]
    simp only [map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply]
    calc
      (∑ k ∈ b.support, v k • j (P.root k) H₀) =
          ∑ k ∈ b.support, (v k : ℂ) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [hsimple k hk]
        simp only [zsmul_eq_mul, mul_one]
      _ = ((∑ k ∈ b.support, v k : ℤ) : ℂ) := by simp only [Int.cast_sum]
  refine ⟨H₀, hsimple, hheight, ?_, ?_⟩
  · intro i
    rw [hheight]
    exact ⟨by simp, Int.cast_ne_zero.mpr (b.height_ne_zero i)⟩
  · intro i
    rw [hheight, Complex.intCast_re]
    exact_mod_cast (b.isPos_iff (i := i))

end Langlands.RootData
