import LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.PolynomialTranslation

/-! # Finite spaces and positive translates -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Osborne

/-- A nonzero finite-dimensional space of functionals on polynomials
is never contained in the span of its strictly positive translates.

Blueprint: harish_chandra.positive_translates
-/
theorem positive_translates (S : Submodule ℂ (Dual ℂ ℂ[X])) [Module.Finite ℂ S]
    (h : S ≤ ⨆ n : ℕ, S.map (translate ^ (n+1))) : S = ⊥ := by
  classical
  have hc := (Submodule.fg_iff_compact S).mp (Module.Finite.iff_fg.mp inferInstance)
  obtain ⟨s,hs⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _ hc _ h
  let b := s.sup id
  let U := ⨆ n : Fin (b+1), S.map (translate ^ n.val)
  have hf : Module.Finite ℂ U := by unfold U; infer_instance
  have hu (j : ℕ) (hj : j ≤ b) : S.map (translate ^ j) ≤ U :=
    le_iSup (fun n : Fin (b+1) ↦ S.map (translate ^ n.val)) ⟨j,Nat.lt_succ_of_le hj⟩
  have hu₀ : S ≤ U := fun v hv ↦ hu 0 (Nat.zero_le b) ⟨v,hv,by rw [pow_zero,End.one_apply]⟩
  have hm (j : ℕ) (hj : j ≤ b) : S.map (translate ^ (j+1)) ≤ U.map translate := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨_,hu j hj ⟨v,hv,rfl⟩,by rw [pow_succ',End.mul_apply]⟩
  have he : U ≤ U.map translate := by
    refine iSup_le fun n ↦ ?_
    obtain ⟨j,hj⟩ := n
    change S.map (translate ^ j) ≤ _
    cases j with
    | zero =>
      rw [pow_zero]
      change S.map (LinearMap.id) ≤ _
      rw [Submodule.map_id]
      exact hs.trans (iSup_le fun j ↦ iSup_le fun hj ↦ hm j (Finset.le_sup (f := id) hj))
    | succ j => exact hm j (Nat.le_of_lt (Nat.lt_of_succ_lt_succ hj))
  have heq := Submodule.eq_of_le_of_finrank_le he (Submodule.finrank_map_le translate U)
  refine bot_unique fun f hF ↦ ?_
  change f = 0
  by_contra hne
  obtain ⟨g,_,hg,hp⟩ := Jacquet.common_vector (fun _ : Unit ↦ translate)
    (fun _ _ _ ↦ rfl) U ⟨f,hu₀ hF,hne⟩
    (fun _ v hv ↦ heq.ge ⟨v,hv,rfl⟩)
  obtain ⟨_,hc'⟩ := hp ()
  exact hg (translate_no_eigenvector hc')

end Langlands.HarishChandra.Osborne
