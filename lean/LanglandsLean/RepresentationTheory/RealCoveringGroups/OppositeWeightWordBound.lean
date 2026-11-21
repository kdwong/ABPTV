import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finite dimensionality from opposite weight bounds

Two Cartan evaluations bound the lengths of the nonzero words in a
spanning family when one evaluation decreases and the opposite one
increases under each letter.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1450000 in
/-- An upper weight bound and the opposite weight comparison bound the
lengths of surviving words in a finite alphabet, hence give finite
dimensionality.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem moduleFinite_of_spanning_weight_words_of_opposite_bound
    {V I : Type*} [AddCommGroup V] [Module ℂ V] [Finite I]
    (T : Module.End ℂ V) (f : List I → V)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤)
    (base baseOpp : ℂ) (a b : I → ℂ) (ha : ∀ i, (a i).re ≤ 0)
    (c : ℝ) (hc : 0 < c) (hb : ∀ i, c ≤ (b i).re)
    (hT : ∀ xs, T (f xs) = (base + (xs.map a).sum) • f xs)
    (hopp : ∀ xs, f xs ≠ 0 → ∃ y : V, y ≠ 0 ∧ T y = (baseOpp + (xs.map b).sum) • y) :
    Module.Finite ℂ V := by
  classical
  have hnonpos (xs : List I) : (xs.map a).sum.re ≤ 0 := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simpa only [List.map_cons, List.sum_cons, Complex.add_re] using add_nonpos (ha i) ih
  let L : Set ℂ := {z | z.re ≤ base.re}
  let P : Submodule ℂ V := ⨆ z ∈ L, Module.End.eigenspace T z
  have hP : P = ⊤ := by
    apply top_unique
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨xs, rfl⟩
    have hL : base + (xs.map a).sum ∈ L := by
      change (base + (xs.map a).sum).re ≤ base.re
      rw [Complex.add_re]
      exact add_le_of_nonpos_right (hnonpos xs)
    have hle : Module.End.eigenspace T (base + (xs.map a).sum) ≤ P :=
      le_iSup₂ (f := fun z (_ : z ∈ L) ↦ Module.End.eigenspace T z) _ hL
    exact hle (Module.End.mem_eigenspace_iff.mpr (hT xs))
  have hBound (y : V) (hy : y ≠ 0) (z : ℂ) (hzy : T y = z • y) : z.re ≤ base.re := by
    by_contra hnot
    have hd : Disjoint (Module.End.eigenspace T z) P :=
      (T.eigenspaces_iSupIndep).disjoint_biSup (show z ∉ L from hnot)
    exact hy ((Submodule.disjoint_def.mp hd) y
      ((Module.End.mem_eigenspace_iff).mpr hzy) (hP.symm ▸ Submodule.mem_top))
  have hpos (xs : List I) : c * (xs.length : ℝ) ≤ (xs.map b).sum.re := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons,
        Complex.add_re]
      linarith [hb i]
  obtain ⟨N, hN⟩ := exists_nat_ge ((base.re - baseOpp.re) / c)
  have hlen (xs : List I) (hx : f xs ≠ 0) : xs.length ≤ N := by
    obtain ⟨y, hy, hTy⟩ := hopp xs hx
    have hz := hBound y hy (baseOpp + (xs.map b).sum) hTy
    rw [Complex.add_re] at hz
    have hdiv : (xs.length : ℝ) ≤ (base.re - baseOpp.re) / c := by
      apply (le_div_iff₀ hc).mpr
      rw [mul_comm]
      linarith [hpos xs]
    exact_mod_cast (hdiv.trans hN)
  let S := {xs : List I // xs.length ≤ N}
  have : Finite S := by
    let e (xs : S) : Σ j : Fin (N + 1), Fin j.val → I :=
      ⟨⟨xs.val.length, Nat.lt_succ_of_le xs.property⟩, xs.val.get⟩
    apply Finite.of_injective e
    intro xs ys he
    apply Subtype.ext
    have hh := congrArg (fun p : Σ j : Fin (N + 1), Fin j.val → I ↦ List.ofFn p.2) he
    simpa only [e, List.ofFn_get] using hh
  have hfinspan : Submodule.span ℂ (Set.range fun xs : S ↦ f xs.val) = ⊤ := by
    apply top_unique
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨xs, rfl⟩
    by_cases hxs : f xs = 0
    · rw [hxs]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨xs, hlen xs hxs⟩, rfl⟩
  let : Module.Finite ℂ (⊤ : Submodule ℂ V) :=
    Module.Finite.iff_fg.mpr (hfinspan ▸ Submodule.fg_span (Set.finite_range _))
  exact Module.Finite.of_surjective (⊤ : Submodule ℂ V).subtype
    (fun y ↦ ⟨⟨y, Submodule.mem_top⟩, rfl⟩)

end Langlands.RealCoveringGroups
