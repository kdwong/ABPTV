import LanglandsLean.AlgebraicGroups.RootData.StandardRootSets
import Mathlib.LinearAlgebra.RootSystem.RootPositive
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# A spanning root family with a short member in odd type B

Home node: `root_data.odd_type_b_root_family`.
The index `(I × Fin 2) ⊕ Unit` is the disjoint union of the coordinate
pairs with one remaining coordinate.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Module Set Submodule
open scoped Classical

namespace Langlands.RootData

/-- Standard odd-rank B coordinates construct a spanning orthogonal family
with a distinguished strictly short member; every other member is maximal,
and the family represents every root length.

Blueprint: root_data.odd_type_b_root_family
-/
theorem exists_spanning_orthogonal_family_with_short_of_rootSetB_odd
    {I ι M N : Type*} [Fintype I] [Nonempty I]
    [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (P : RootPairing ι ℝ M N) [P.IsCrystallographic]
    (B : P.RootPositiveForm ℤ) (e : Basis ((I × Fin 2) ⊕ Unit) ℝ M)
    (c : ℝ) (hc : 0 < c)
    (he : ∀ i j, B.form (e i) (e j) = if i = j then c else 0)
    (hroots : Set.range P.root = rootSetB e) :
    ∃ (S : Finset ι) (s : ι), s ∈ S ∧ P.root s = e (Sum.inr ()) ∧
      (↑S : Set ι).Pairwise (fun i j ↦ P.pairing i j = 0) ∧
      (∀ i ∈ S, i ≠ s → ∀ j, B.rootLength j ≤ B.rootLength i) ∧
      (∃ j ∈ S, B.rootLength s < B.rootLength j) ∧
      (∀ i, ∃ j ∈ S, B.rootLength i = B.rootLength j) ∧
      Submodule.span ℝ (P.root '' (↑S : Set ι)) = ⊤ := by
  classical
  let v : ((I × Fin 2) ⊕ Unit) → M := Sum.elim
    (fun p ↦ e (Sum.inl (p.1, 0)) +
      (if p.2 = 0 then (1 : ℝ) else -1) • e (Sum.inl (p.1, 1)))
    (fun _ ↦ e (Sum.inr ()))
  have hex (p : (I × Fin 2) ⊕ Unit) : ∃ j, P.root j = v p := by
    change v p ∈ Set.range P.root
    rw [hroots]
    rcases p with ⟨i, a⟩ | ⟨⟩
    · refine Or.inr ⟨Sum.inl (i, 0), Sum.inl (i, 1), by simp,
        1, (if a = 0 then (1 : ℝ) else -1), Or.inl rfl, ?_, ?_⟩
      · by_cases h : a = 0 <;> simp [h]
      · simp [v]
    · exact Or.inl ⟨Sum.inr (), 1, Or.inl rfl, by simp [v]⟩
  choose u hu using hex
  let S := Finset.univ.image u
  let s := u (Sum.inr ())
  let l := u (Sum.inl (Classical.choice (inferInstance : Nonempty I), 0))
  have hform (p q : (I × Fin 2) ⊕ Unit) :
      B.form (v p) (v q) =
        if p = q then p.elim (fun _ ↦ 2 * c) (fun _ ↦ c) else 0 := by
    rcases p with ⟨i, a⟩ | ⟨⟩ <;> rcases q with ⟨j, b⟩ | ⟨⟩
    · fin_cases a <;> fin_cases b <;> by_cases hij : i = j <;>
        simp [v, map_add, LinearMap.add_apply, he, Prod.mk.injEq, hij] <;> ring
    · fin_cases a <;> simp [v, map_add, LinearMap.add_apply, he]
    · fin_cases b <;> simp [v, map_add, LinearMap.add_apply, he]
    · simp [v, he]
  have hsNorm : B.form (P.root s) (P.root s) = c := by
    simp only [s, hu, hform, ite_true, Sum.elim_inr]
  have hlNorm : B.form (P.root l) (P.root l) = 2 * c := by
    simp only [l, hu, hform, ite_true, Sum.elim_inl]
  have hbound (j : ι) : B.form (P.root j) (P.root j) ≤ 2 * c :=
    form_self_le_of_mem_rootSetB B.form e c hc.le
      (fun i j ↦ by by_cases hij : i = j <;> simpa [hij] using he i j)
      (by rw [← hroots]; exact Set.mem_range_self j)
  have hlength (j : ι) : B.form (P.root j) (P.root j) = c ∨
      B.form (P.root j) (P.root j) = 2 * c := by
    have hj : P.root j ∈ rootSetB e := by rw [← hroots]; exact Set.mem_range_self j
    rcases hj with ⟨i, ε, hε, hEq⟩ | ⟨i, k, hik, ε, η, hε, hη, hEq⟩
    · left
      rw [hEq]
      rcases hε with rfl | rfl <;> simp [he]
    · right
      rw [hEq]
      rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;>
        simp [map_add, LinearMap.add_apply, he, hik, hik.symm] <;> ring
  refine ⟨S, s, by simp [S, s], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hu (Sum.inr ())
  · intro α hα β hβ hne
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hα
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hβ
    have hpq : p ≠ q := fun h ↦ hne (congrArg u h)
    apply (B.toInvariantForm.apply_root_root_zero_iff (u p) (u q)).mp
    change B.form (P.root (u p)) (P.root (u q)) = 0
    rw [hu, hu, hform, if_neg hpq]
  · intro α hα hne j
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hα
    rcases p with p | ⟨⟩
    · have hnorm : B.form (P.root (u (Sum.inl p))) (P.root (u (Sum.inl p))) = 2 * c := by
        simp only [hu, hform, ite_true, Sum.elim_inl]
      have hreal : (B.rootLength j : ℝ) ≤ (B.rootLength (u (Sum.inl p)) : ℝ) := by
        change algebraMap ℤ ℝ (B.rootLength j) ≤
          algebraMap ℤ ℝ (B.rootLength (u (Sum.inl p)))
        rw [B.algebraMap_rootLength, B.algebraMap_rootLength, hnorm]
        exact hbound j
      exact_mod_cast hreal
    · exact (hne rfl).elim
  · refine ⟨l, by simp [S, l], ?_⟩
    have hreal : (B.rootLength s : ℝ) < (B.rootLength l : ℝ) := by
      change algebraMap ℤ ℝ (B.rootLength s) < algebraMap ℤ ℝ (B.rootLength l)
      rw [B.algebraMap_rootLength, B.algebraMap_rootLength, hsNorm, hlNorm]
      linarith
    exact_mod_cast hreal
  · intro i
    rcases hlength i with hi | hi
    · refine ⟨s, by simp [S, s], ?_⟩
      apply Int.cast_injective (α := ℝ)
      change algebraMap ℤ ℝ (B.rootLength i) = algebraMap ℤ ℝ (B.rootLength s)
      rw [B.algebraMap_rootLength, B.algebraMap_rootLength, hi, hsNorm]
    · refine ⟨l, by simp [S, l], ?_⟩
      apply Int.cast_injective (α := ℝ)
      change algebraMap ℤ ℝ (B.rootLength i) = algebraMap ℤ ℝ (B.rootLength l)
      rw [B.algebraMap_rootLength, B.algebraMap_rootLength, hi, hlNorm]
  · let W := Submodule.span ℝ (P.root '' (↑S : Set ι))
    have hv (p : (I × Fin 2) ⊕ Unit) : v p ∈ W := by
      rw [← hu]
      exact Submodule.subset_span ⟨u p, by simp [S], rfl⟩
    apply top_unique
    rw [← e.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    rcases p with ⟨i, a⟩ | p
    · fin_cases a
      · have h : (1 / 2 : ℝ) • (v (Sum.inl (i, 0)) + v (Sum.inl (i, 1))) ∈ W :=
          W.smul_mem _ (W.add_mem (hv (Sum.inl (i, 0))) (hv (Sum.inl (i, 1))))
        have heq : (1 / 2 : ℝ) • (v (Sum.inl (i, 0)) + v (Sum.inl (i, 1))) =
            e (Sum.inl (i, 0)) := by
          norm_num [v]
          module
        exact heq ▸ h
      · have h : (1 / 2 : ℝ) • (v (Sum.inl (i, 0)) - v (Sum.inl (i, 1))) ∈ W :=
          W.smul_mem _ (W.sub_mem (hv (Sum.inl (i, 0))) (hv (Sum.inl (i, 1))))
        have heq : (1 / 2 : ℝ) • (v (Sum.inl (i, 0)) - v (Sum.inl (i, 1))) =
            e (Sum.inl (i, 1)) := by
          norm_num [v]
          module
        exact heq ▸ h
    · cases p
      simpa [v, W] using hv (Sum.inr ())

end Langlands.RootData
