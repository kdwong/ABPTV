import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.PositiveParameter

/-! # A dominant weight on a Weyl orbit -/

noncomputable section

open RootPairing TauCeti

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι U W : Type*} [Fintype ι]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
  (P : RootPairing ι ℝ U W) [P.IsCrystallographic] [P.IsReduced] [P.flip.IsReduced]
  (b : P.Base)

/-- The closed dominant chamber suffices for the weak inequality.

Blueprint: unitary_shimura.weyl_maximum
-/
theorem weyl_maximum (a : U →ₗ[ℝ] ℝ) (ξ : U)
    (ha : ∀ i ∈ b.support, 0 ≤ a (P.root i))
    (hξ : ∀ i ∈ b.support, 0 ≤ P.coroot' i ξ) (w : P.weylGroup) :
    a (w • ξ) ≤ a ξ := by
  obtain ⟨l,rfl,hl⟩ := exists_word_length_eq_inversion_count P b w
  have hpos : ∀ f ∈ reducedWeylFactors P b l, 0 ≤ P.coroot' f.2 ξ := by
    intro f hf
    have hi := (reducedWeylFactors_mem_inversions P b l hl.symm f hf).1
    obtain ⟨c,_,hc⟩ := exists_coroot_eq_sum_nat_of_mem_posRoots P b hi
    change 0 ≤ P.toLinearMap ξ (P.coroot f.2)
    rw [hc,map_sum]
    exact Finset.sum_nonneg fun i h ↦ by
      rw [map_nsmul,nsmul_eq_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (hξ i h)
  clear hl
  induction l with
  | nil =>
    change a ((1 : P.weylGroup) • ξ) ≤ a ξ
    rw [one_smul]
  | cons i l ih =>
    let v := wordProd P b l
    have hp : 0 ≤ P.coroot' i (v • ξ) := by
      have he := P.coroot'_weylGroupToPerm_smul v (P.weylGroupToPerm v⁻¹ i) ξ
      simp only [map_inv,Equiv.Perm.inv_def,Equiv.apply_symm_apply] at he
      rw [he]
      exact hpos (i,P.weylGroupToPerm v⁻¹ i) List.mem_cons_self
    rw [wordProd_cons,mul_smul]
    change a (P.reflection i (v • ξ)) ≤ a ξ
    rw [P.reflection_apply,map_sub,map_smul a (P.coroot' i (v • ξ)) (P.root i),smul_eq_mul]
    exact (sub_le_self _ (mul_nonneg hp (ha i i.property))).trans
      (ih fun f hf ↦ hpos f (List.mem_cons.mpr (Or.inr hf)))

end Langlands.RealCoveringGroups.StandardIntegral
