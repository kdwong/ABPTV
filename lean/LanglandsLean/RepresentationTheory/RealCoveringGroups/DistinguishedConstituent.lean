import Mathlib.Order.JordanHolder

/-!
# Selection of a composition factor

A property of submodules detected by the presence of a fixed compact type is
increasing along a composition series. Under exactness and multiplicity one,
its single transition detects the distinguished irreducible factor.
-/

namespace Langlands.RealCoveringGroups

open JordanHolderLattice

/-- An increasing property absent at the beginning and present at the end of
a composition series first holds at a unique successive factor.

Blueprint: unitary_shimura.composition_factor_multiplicity_one
-/
theorem existsUnique_compositionSeries_step {L : Type*}
    [Lattice L] [JordanHolderLattice L] (s : CompositionSeries L)
    (P : L → Prop) (hmono : Monotone P) (hfirst : ¬ P s.head) (hlast : P s.last) :
    ∃! i : Fin s.length, ¬ P (s i.castSucc) ∧ P (s i.succ) := by
  classical
  let Q : Fin (s.length + 1) → Prop := fun i ↦ P (s i)
  have hQ : ∃ i, Q i := ⟨Fin.last _, hlast⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin s.length, j.succ = Fin.find Q hQ :=
    Fin.exists_succ_eq.mpr (fun he ↦ hfirst ((Fin.find_eq_zero hQ).mp he))
  have hjQ : Q j.succ := hj.symm ▸ Fin.find_spec hQ
  have hj0 : ¬ Q j.castSucc := by
    apply Fin.find_min hQ
    rw [← hj]
    exact Fin.castSucc_lt_succ
  refine ⟨j, ⟨hj0, hjQ⟩, fun i hi ↦ ?_⟩
  apply le_antisymm
  · by_contra! h
    exact hi.1 (hmono (s.strictMono.monotone (by
      change j.val + 1 ≤ i.val
      omega)) hjQ)
  · by_contra! h
    exact hj0 (hmono (s.strictMono.monotone (by
      change i.val + 1 ≤ j.val
      omega)) hi.2)


/-- If a nonnegative integral multiplicity is one in the whole module,
additivity along a composition series forces exactly one simple factor to
have multiplicity one, and every other factor to have multiplicity zero.

Blueprint: unitary_shimura.composition_factor_multiplicity_one
-/
theorem exists_factor_of_multiplicity_one {L : Type*}
    [Lattice L] [JordanHolderLattice L] (s : CompositionSeries L)
    (m : L → ℕ) (hmono : Monotone m) (hfirst : m s.head = 0) (hlast : m s.last = 1)
    (q : Fin s.length → ℕ)
    (hadd : ∀ i, m (s i.succ) = m (s i.castSucc) + q i) :
    ∃ i, q i = 1 ∧ ∀ j ≠ i, q j = 0 := by
  obtain ⟨i, hi, huniq⟩ := existsUnique_compositionSeries_step s (fun x ↦ 0 < m x)
    (fun _ _ hxy hx ↦ hx.trans_le (hmono hxy)) (by simp [hfirst]) (by simp [hlast])
  have hbound (j : Fin s.length) : m (s j.succ) ≤ 1 := hlast ▸ hmono (s.le_last j.succ)
  refine ⟨i, ?_, fun j hj ↦ ?_⟩
  · have ha := hadd i
    have hb := hbound i
    obtain ⟨hc, hd⟩ := hi
    change ¬ 0 < m (s i.castSucc) at hc
    change 0 < m (s i.succ) at hd
    omega
  · by_contra hq
    have ha := hadd j
    have hb := hbound j
    exact hj (huniq j ⟨by omega, by omega⟩)

end Langlands.RealCoveringGroups
