import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.CartanRefinement

/-! # Positive Killing lengths in a complex Cartan -/

noncomputable section

open LieModule LieAlgebra

namespace Langlands.HarishChandra.Jacquet

variable {s : Type*} [LieRing s] [LieAlgebra ℂ s] [FiniteDimensional ℂ s] [IsKilling ℂ s]
  {t : LieSubalgebra ℂ s} [t.IsCartanSubalgebra]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The sum of root squares on a direction with real root values.

Blueprint: harish_chandra.cartan_killing_lengths
-/
theorem real_killing_length (H : t)
    (hr : ∀ β : t.root, ∃ r : ℝ, β.val H = (r : ℂ))
    (hn : ∃ β : t.root, β.val H ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ traceForm ℂ t s H H = (d : ℂ) := by
  choose r he using hr
  refine ⟨∑ β : t.root, (r β)^2,?_,?_⟩
  · obtain ⟨β,hβ⟩ := hn
    have hb : r β ≠ 0 := fun hz ↦ hβ (by rw [he β,hz,Complex.ofReal_zero])
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨β,Finset.mem_univ _,sq_pos_of_ne_zero hb⟩
  rw [← restrict_killingForm,IsKilling.restrict_killingForm_eq_sum,
    LinearMap.sum_apply,LinearMap.sum_apply,← Finset.sum_attach,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  change β.val H * β.val H = (↑((r β)^2) : ℂ)
  rw [he β,Complex.ofReal_pow,pow_two]

/-- A coroot is the Killing dual of the root times half its positive squared length.

Blueprint: harish_chandra.cartan_killing_lengths
-/
theorem coroot_length (α : t.root) :
    ∃ d : ℝ, 0 < d ∧ traceForm ℂ t s (IsKilling.coroot α.val) (IsKilling.coroot α.val) =
        (d : ℂ) ∧ ∀ Y : t, 2 * traceForm ℂ t s (IsKilling.coroot α.val) Y =
          (d : ℂ) * α.val Y := by
  have h₂ := IsKilling.root_apply_coroot (t.isNonZero_coe_root α)
  have h (β : t.root) : ∃ r : ℝ, β.val (IsKilling.coroot α.val) = (r : ℂ) := by
    let R := IsKilling.rootSystem t
    refine ⟨↑(R.pairingIn ℤ β α),?_⟩
    rw [Complex.ofReal_intCast]
    exact (R.algebraMap_pairingIn ℤ β α).symm
  obtain ⟨d,hd,he⟩ := real_killing_length _ h ⟨α,by rw [h₂]; norm_num⟩
  refine ⟨d,hd,he,fun Y ↦ ?_⟩
  rw [← he,IsKilling.traceForm_coroot,IsKilling.traceForm_coroot,h₂]
  simp only [nsmul_eq_mul,smul_eq_mul]
  ring

end Langlands.HarishChandra.Jacquet
