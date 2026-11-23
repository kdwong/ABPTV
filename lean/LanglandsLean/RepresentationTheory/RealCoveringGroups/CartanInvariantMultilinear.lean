import LanglandsLean.RepresentationTheory.RealCoveringGroups.MultilinearDiagonalVanishing
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MultilinearPartialDiagonal
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Restriction of invariant multilinear forms to a Cartan subalgebra -/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

private theorem partial_diagonal_eq_zero_of_mul_eq_zero
    {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (B : MultilinearMap ℂ (fun _ : Fin n ↦ V) ℂ) (s : Finset (Fin n))
    (A : Submodule ℂ V) (x : Fin n → V) (α : A →ₗ[ℂ] ℂ) (hα : α ≠ 0)
    (h : ∀ H : A, α H * B (fun i ↦ if i ∈ s then x i else (H : V)) = 0) :
    ∀ H : A, B (fun i ↦ if i ∈ s then x i else (H : V)) = 0 := by
  classical
  let p (i : Fin n) := i ∉ s
  let e := Fintype.equivFin {i // p i}
  let C := ((B.domDomRestrict p (fun i ↦ x i)).compLinearMap
    (fun _ ↦ A.subtype)).domDomCongr e
  have hC (H : A) : C (fun _ ↦ H) = B (fun i ↦ if i ∈ s then x i else (H : V)) := by
    change B (fun i ↦ if _hi : p i then (H : V) else x i) = _
    congr 1
    funext i
    by_cases hi : i ∈ s <;> simp [p, hi]
  have hzero := multilinear_diagonal_eq_zero_of_linear_mul_eq_zero C α hα
    (fun H ↦ by rw [hC]; exact h H)
  intro H
  exact (hC H).symm.trans (hzero H)

set_option backward.isDefEq.respectTransparency false in
/-- A symmetric infinitesimally invariant multilinear form is determined by
its restriction to a Cartan subalgebra. -/
theorem invariant_symmetricMultilinear_eq_zero_of_cartan
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
    (a : LieSubalgebra ℂ g) [a.IsCartanSubalgebra] {n : ℕ}
    (B : MultilinearMap ℂ (fun _ : Fin n ↦ g) ℂ)
    (hB : ∀ (e : Equiv.Perm (Fin n)) (x : Fin n → g), B (x ∘ e) = B x)
    (hInv : ∀ (Y : g) (x : Fin n → g), ∑ i, B (Function.update x i ⁅Y, x i⁆) = 0)
    (hCartan : ∀ x : Fin n → g, (∀ i, x i ∈ a) → B x = 0) : B = 0 := by
  classical
  have hSlots (s : Finset (Fin n)) : ∀ x : Fin n → g, (∀ i, i ∉ s → x i ∈ a) → B x = 0 := by
    induction s using Finset.induction_on with
    | empty => exact fun x hx ↦ hCartan x (fun i ↦ hx i (Finset.notMem_empty i))
    | @insert j s hjs ih =>
      intro x hx
      let f := B.toLinearMap x j
      have hA : a.toSubmodule ≤ LinearMap.ker f := by
        intro z hz
        change z ∈ a at hz
        apply LinearMap.mem_ker.mpr
        apply ih
        intro i hi
        by_cases hij : i = j
        · simpa only [hij, Function.update_self] using hz
        · rw [Function.update_of_ne hij]
          exact hx i (fun hmem ↦ (Finset.mem_insert.mp hmem).elim hij hi)
      have hR (α : Weight ℂ a g) (hα : α.IsNonZero) :
          (rootSpace a α).toSubmodule ≤ LinearMap.ker f := by
        intro Y hY
        apply LinearMap.mem_ker.mpr
        change B (Function.update x j Y) = 0
        let w := Function.update x j Y
        apply symmetricMultilinear_eq_zero_of_partial_diagonal B hB (insert j s)
          a.toSubmodule w
        · intro i hi
          have hij : i ≠ j := fun he ↦ hi (he ▸ Finset.mem_insert_self j s)
          change w i ∈ a
          simpa only [w, Function.update_of_ne hij] using hx i hi
        · apply partial_diagonal_eq_zero_of_mul_eq_zero B (insert j s) a.toSubmodule w
            (α : a →ₗ[ℂ] ℂ) (Weight.coe_toLinear_ne_zero_iff.2 hα)
          intro H
          let y (i : Fin n) := if i ∈ s then x i else (H : g)
          have hterm (i : Fin n) (hi : i ∈ s) : B (Function.update y i ⁅Y, y i⁆) = 0 := by
            apply ih
            intro k hk
            have hki : k ≠ i := by
              intro he
              subst k
              exact hk hi
            rw [Function.update_of_ne hki]
            change (if k ∈ s then x k else (H : g)) ∈ a
            rw [if_neg hk]
            exact H.property
          have hvalues (i : Fin n) (hi : i ∉ s) :
              B (Function.update y i ⁅Y, y i⁆) =
                -(α H) * B (Function.update y j Y) := by
            have hyi : y i = (H : g) := if_neg hi
            have hbr : ⁅Y, y i⁆ = (-(α H)) • Y := by
              rw [hyi, ← lie_skew Y (H : g), neg_smul]
              exact congrArg Neg.neg (IsKilling.lie_eq_smul_of_mem_rootSpace hY H)
            have hy : y ∘ Equiv.swap i j = y := by
              funext k
              by_cases hki : k = i
              · subst k
                simp only [Function.comp_apply, Equiv.swap_apply_left, y, if_neg hi, if_neg hjs]
              by_cases hkj : k = j
              · subst k
                simp only [Function.comp_apply, Equiv.swap_apply_right, y, if_neg hi, if_neg hjs]
              · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]
            have hperm := hB (Equiv.swap i j) (Function.update y i Y)
            rw [Function.update_comp_equiv, hy, Equiv.symm_swap, Equiv.swap_apply_left] at hperm
            rw [hbr, B.map_update_smul, smul_eq_mul, ← hperm]
          let t := Finset.univ \ s
          have hs : ∑ i ∈ t, B (Function.update y i ⁅Y, y i⁆) = 0 := by
            rw [Finset.sum_subset (Finset.subset_univ t)]
            · exact hInv Y y
            · intro i _ hi
              exact hterm i (by simpa [t] using hi)
          have hscalar : (t.card : ℂ) * (-(α H) * B (Function.update y j Y)) = 0 := by
            calc
              _ = ∑ _i ∈ t, (-(α H) * B (Function.update y j Y)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
              _ = ∑ i ∈ t, B (Function.update y i ⁅Y, y i⁆) := by
                apply Finset.sum_congr rfl
                exact fun i hi ↦ (hvalues i (Finset.mem_sdiff.mp hi).2).symm
              _ = 0 := hs
          have hcard : (t.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
            (Finset.card_ne_zero_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjs⟩))
          have hv := (mul_eq_zero.mp hscalar).resolve_left hcard
          rw [neg_mul, neg_eq_zero] at hv
          have he : (fun i ↦ if i ∈ insert j s then w i else (H : g)) = Function.update y j Y := by
            funext i
            by_cases hij : i = j
            · subst i
              simp [w]
            by_cases hi : i ∈ s <;> simp [w, y, hi, hij]
          rw [he]
          exact hv
      have htop := congrArg LieSubmodule.toSubmodule (cartan_sup_iSup_rootSpace_eq_top a)
      simp only [LieSubmodule.sup_toSubmodule, LieSubmodule.iSup_toSubmodule,
        LieSubmodule.top_toSubmodule] at htop
      have hker : (⊤ : Submodule ℂ g) ≤ LinearMap.ker f := by
        rw [← htop]
        exact sup_le hA (iSup₂_le hR)
      have hz := LinearMap.mem_ker.mp (hker (Submodule.mem_top (x := x j)))
      change B (Function.update x j (x j)) = 0 at hz
      simpa only [Function.update_eq_self] using hz
  ext x
  exact hSlots Finset.univ x (fun i hi ↦ (hi (Finset.mem_univ i)).elim)

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.invariant_symmetricMultilinear_eq_zero_of_cartan
