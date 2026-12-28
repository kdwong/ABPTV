import LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.GradedLayers

/-! # A uniform depth for the first quotient of submodules -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {A : End ℂ V} {N : Set (End ℂ V)} {S : Finset ℝ}

/-- The depth in an Artin–Rees inclusion is bounded independently of
the submodule if ordinary exponents lie in a fixed strip.

Blueprint: harish_chandra.uniform_intersection
-/
theorem uniform_intersection
    (hN : ∀ Y ∈ N, ∃ t ∈ S, ∀ v, A (Y v) - Y (A v) = (t : ℂ) • Y v)
    {ε b c : ℝ} (hS : ∀ t ∈ S, ε ≤ t) (he : 0 < ε)
    {p : Polynomial ℂ} (ha : ∀ v, aeval A p v ∈ power N 1)
    (hp : ∀ z : ℂ, z.re < b → p.eval z ≠ 0)
    {U L : Submodule ℂ V} (hu : ∀ v ∈ U, A v ∈ U) (hl : ∀ v ∈ L, A v ∈ L)
    {q : Polynomial ℂ} (hq : ∀ v ∈ U, aeval A q v ∈ L)
    (hc : ∀ z : ℂ, c < z.re → q.eval z ≠ 0)
    (hr : ∃ m, U ⊓ power N m ≤ L) {d : ℕ} (hd : c < b + d * ε) :
    U ⊓ power N d ≤ L := by
  obtain ⟨m,hm⟩ := hr
  suffices h : ∀ k j : ℕ, d ≤ j → m ≤ j+k → U ⊓ power N j ≤ L from
    h m d le_rfl (Nat.le_add_left _ _)
  intro k
  induction k with
  | zero =>
    intro j _ hj
    exact (inf_le_inf_left _ (antitone N hj)).trans hm
  | succ k ih =>
    intro j hj hj'
    obtain ⟨Q,hQ,hstep⟩ := layer_polynomial hN hS ha hp j
    have hcop : IsCoprime q Q := by
      apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ q Q).mpr
      intro z
      change q.eval z ≠ 0 ∨ Q.eval z ≠ 0
      rcases lt_or_ge c z.re with hz | hz
      · exact Or.inl (hc z hz)
      exact Or.inr (hQ z (hz.trans_lt (hd.trans_le (add_le_add_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) he.le) _))))
    obtain ⟨r,s,heq⟩ := hcop
    rintro v ⟨hv,hw⟩
    have hh : aeval A (r*q+s*Q) v = v := by rw [heq,map_one,End.one_apply]
    rw [← hh,map_add,map_mul,map_mul,LinearMap.add_apply,End.mul_apply,End.mul_apply]
    exact L.add_mem (polynomial_mem hl r _ (hq v hv))
      (ih (j+1) (Nat.le_succ_of_le hj) (by omega)
        ⟨polynomial_mem hu s _ (polynomial_mem hu Q v hv),
          polynomial_mem (A := A) (S := power N (j+1))
            (fun _ h ↦ grading_stable hN _ h) s _ (hstep v hw)⟩)

end Langlands.HarishChandra.Jacquet
