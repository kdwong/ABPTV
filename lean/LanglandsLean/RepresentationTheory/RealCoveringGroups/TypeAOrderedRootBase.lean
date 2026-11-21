import Mathlib.LinearAlgebra.RootSystem.BaseExists
import Mathlib.Data.Real.Basic

/-! # The base of adjacent coordinate differences in type A -/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- If all roots are coordinate differences, the linearly independent
adjacent differences determine a root base with its prescribed order.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem exists_typeABase_of_ordered_root_differences
    {n : ℕ} {ι U V : Type*} [Fintype ι]
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (P : RootPairing ι ℝ U V) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (f : Fin (n + 1) → U) (s : Fin n ↪ ι)
    (hs : ∀ i, P.root (s i) = f i.castSucc - f i.succ)
    (hindep : LinearIndependent ℝ (P.root ∘ s))
    (hall : ∀ α : ι, ∃ p q : Fin (n + 1), P.root α = f p - f q) :
    ∃ (b : P.Base) (t : b.support ≃ Fin n), ∀ i : b.support, s (t i) = (i : ι) := by
  classical
  let S := AddSubmonoid.closure (P.root '' Set.range s)
  have hstep (i : Fin n) : f i.castSucc - f i.succ ∈ S := by
    rw [← hs i]
    exact AddSubmonoid.subset_closure ⟨s i, ⟨i, rfl⟩, rfl⟩
  have hchain : ∀ (m : ℕ) (q : Fin (n + 1)), q.val = m →
      ∀ p : Fin (n + 1), p.val ≤ m → f p - f q ∈ S := by
    intro m
    induction m with
    | zero =>
      intro q hq p hp
      have hpq : p = q := Fin.ext (by omega)
      simpa only [hpq, sub_self] using S.zero_mem
    | succ m ih =>
      intro q hq p hp
      by_cases hpq : p = q
      · simpa only [hpq, sub_self] using S.zero_mem
      have hne : p.val ≠ q.val := fun h ↦ hpq (Fin.ext h)
      let i : Fin n := ⟨m, by have h := q.isLt; omega⟩
      have hq' : i.succ = q := Fin.ext hq.symm
      have h := S.add_mem (ih i.castSucc rfl p (by omega)) (hstep i)
      rwa [sub_add_sub_cancel, hq'] at h
  have hroots (α : ι) : P.root α ∈ S ∨ -P.root α ∈ S := by
    obtain ⟨p, q, hα⟩ := hall α
    rw [hα]
    rcases le_total p.val q.val with h | h
    · exact Or.inl (hchain q.val q rfl p h)
    · exact Or.inr (by simpa only [neg_sub] using hchain p.val p rfl q h)
  let b := RootPairing.Base.mk' P (Set.range s)
    ((linearIndepOn_range_iff s.injective P.root).mpr hindep) hroots
  have hb : (b.support : Set ι) = Set.range s := by
    simp [b, RootPairing.Base.mk']
  let e₀ : Fin n ≃ Set.range s := Equiv.ofInjective s s.injective
  let e : Fin n ≃ b.support := e₀.trans (Equiv.setCongr hb.symm)
  refine ⟨b, e.symm, fun i ↦ ?_⟩
  have he := congrArg Subtype.val (e.apply_symm_apply i)
  change s (e.symm i) = (i : ι) at he
  exact he

end Langlands.RealCoveringGroups
