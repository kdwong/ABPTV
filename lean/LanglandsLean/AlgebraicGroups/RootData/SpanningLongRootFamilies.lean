import LanglandsLean.AlgebraicGroups.RootData.StandardRootSets
import Mathlib.LinearAlgebra.RootSystem.RootPositive
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Spanning orthogonal long-root families in standard coordinates

Home node: `root_data.spanning_orthogonal_long_families`.
The family members are indices of the original root pairing.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Module Set Submodule
open scoped Classical

namespace Langlands.RootData

variable {I ι M N : Type*} [Fintype I]
  [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) [P.IsCrystallographic]

/-- In standard C coordinates the roots twice the coordinate basis form a
spanning orthogonal family of roots of maximal canonical squared length.

Blueprint: root_data.spanning_orthogonal_long_families
-/
theorem exists_spanning_orthogonal_maximal_family_of_rootSetC
    (B : P.RootPositiveForm ℤ) (e : Basis I ℝ M) (c : ℝ) (hc : 0 < c)
    (he : ∀ i j, B.form (e i) (e j) = if i = j then c else 0)
    (hroots : Set.range P.root = rootSetC e) :
    ∃ S : Finset ι,
      P.root '' (↑S : Set ι) = Set.range (fun i ↦ (2 : ℝ) • e i) ∧
      (↑S : Set ι).Pairwise (fun i j ↦ P.pairing i j = 0) ∧
      (∀ i ∈ S, ∀ j, B.rootLength j ≤ B.rootLength i) ∧
      Submodule.span ℝ (P.root '' (↑S : Set ι)) = ⊤ := by
  classical
  have hmem (i : I) : ∃ j, P.root j = (2 : ℝ) • e i := by
    have h : (2 : ℝ) • e i ∈ rootSetC e :=
      Or.inl ⟨i, 1, Or.inl rfl, by simp⟩
    rwa [← hroots] at h
  choose u hu using hmem
  let S := Finset.univ.image u
  have himage : P.root '' (↑S : Set ι) = Set.range (fun i ↦ (2 : ℝ) • e i) := by
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      exact ⟨i, (hu i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨u i, by simp [S], hu i⟩
  have hnorm (i : I) : B.form (P.root (u i)) (P.root (u i)) = 4 * c := by
    rw [hu]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, he, ite_true]
    ring
  have hbound (j : ι) : B.form (P.root j) (P.root j) ≤ 4 * c := by
    exact form_self_le_of_mem_rootSetC B.form e c hc.le
      (fun i j ↦ by by_cases hij : i = j <;> simpa [hij] using he i j)
      (by rw [← hroots]; exact Set.mem_range_self j)
  refine ⟨S, himage, ?_, ?_, ?_⟩
  · intro α hα β hβ hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hα
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hβ
    have hij : i ≠ j := fun h ↦ hne (congrArg u h)
    apply (B.toInvariantForm.apply_root_root_zero_iff (u i) (u j)).mp
    rw [hu, hu]
    simp [map_smul, LinearMap.smul_apply, he, hij]
  · intro α hα j
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hα
    have hreal : (B.rootLength j : ℝ) ≤ (B.rootLength (u i) : ℝ) := by
      change algebraMap ℤ ℝ (B.rootLength j) ≤ algebraMap ℤ ℝ (B.rootLength (u i))
      rw [B.algebraMap_rootLength, B.algebraMap_rootLength, hnorm]
      exact hbound j
    exact_mod_cast hreal
  · apply top_unique
    rw [← e.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hm : P.root (u i) ∈ Submodule.span ℝ (P.root '' (↑S : Set ι)) :=
      Submodule.subset_span ⟨u i, by simp [S], rfl⟩
    simpa [hu, smul_smul] using Submodule.smul_mem
      (Submodule.span ℝ (P.root '' (↑S : Set ι))) (1 / 2 : ℝ) hm

private theorem exists_spanning_orthogonal_maximal_family_of_coordinate_pairs
    (B : P.RootPositiveForm ℤ) (e : Basis (I × Fin 2) ℝ M) (c : ℝ)
    (he : ∀ i j, B.form (e i) (e j) = if i = j then c else 0)
    (hmem : ∀ i : I × Fin 2, e (i.1, 0) +
      (if i.2 = 0 then (1 : ℝ) else -1) • e (i.1, 1) ∈ Set.range P.root)
    (hbound : ∀ j, B.form (P.root j) (P.root j) ≤ 2 * c) :
    ∃ S : Finset ι,
      (↑S : Set ι).Pairwise (fun i j ↦ P.pairing i j = 0) ∧
      (∀ i ∈ S, ∀ j, B.rootLength j ≤ B.rootLength i) ∧
      Submodule.span ℝ (P.root '' (↑S : Set ι)) = ⊤ := by
  classical
  let v (i : I × Fin 2) := e (i.1, 0) +
    (if i.2 = 0 then (1 : ℝ) else -1) • e (i.1, 1)
  have hex (i : I × Fin 2) : ∃ j, P.root j = v i := hmem i
  choose u hu using hex
  let S := Finset.univ.image u
  have hform (p q : I × Fin 2) :
      B.form (v p) (v q) = if p = q then 2 * c else 0 := by
    rcases p with ⟨i, a⟩
    rcases q with ⟨j, b⟩
    fin_cases a <;> fin_cases b <;> by_cases hij : i = j <;>
      simp [v, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        he, Prod.mk.injEq, hij] <;> ring
  refine ⟨S, ?_, ?_, ?_⟩
  · intro α hα β hβ hne
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hα
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hβ
    have hpq : p ≠ q := fun h ↦ hne (congrArg u h)
    apply (B.toInvariantForm.apply_root_root_zero_iff (u p) (u q)).mp
    change B.form (P.root (u p)) (P.root (u q)) = 0
    rw [hu, hu, hform, if_neg hpq]
  · intro α hα j
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hα
    have hnorm : B.form (P.root (u p)) (P.root (u p)) = 2 * c := by
      rw [hu, hform, if_pos rfl]
    have hreal : (B.rootLength j : ℝ) ≤ (B.rootLength (u p) : ℝ) := by
      change algebraMap ℤ ℝ (B.rootLength j) ≤ algebraMap ℤ ℝ (B.rootLength (u p))
      rw [B.algebraMap_rootLength, B.algebraMap_rootLength, hnorm]
      exact hbound j
    exact_mod_cast hreal
  · let W := Submodule.span ℝ (P.root '' (↑S : Set ι))
    have hv (p : I × Fin 2) : v p ∈ W := by
      rw [← hu]
      exact Submodule.subset_span ⟨u p, by simp [S], rfl⟩
    apply top_unique
    rw [← e.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, a⟩, rfl⟩
    fin_cases a
    · have h : (1 / 2 : ℝ) • (v (i, 0) + v (i, 1)) ∈ W :=
        W.smul_mem _ (W.add_mem (hv (i, 0)) (hv (i, 1)))
      have heq : (1 / 2 : ℝ) • (v (i, 0) + v (i, 1)) = e (i, 0) := by
        norm_num [v]
        module
      exact heq ▸ h
    · have h : (1 / 2 : ℝ) • (v (i, 0) - v (i, 1)) ∈ W :=
        W.smul_mem _ (W.sub_mem (hv (i, 0)) (hv (i, 1)))
      have heq : (1 / 2 : ℝ) • (v (i, 0) - v (i, 1)) = e (i, 1) := by
        norm_num [v]
        module
      exact heq ▸ h

/-- In standard B coordinates of even rank, the signed long roots on each
coordinate pair form a spanning orthogonal family of maximal-length roots.

Blueprint: root_data.spanning_orthogonal_long_families
-/
theorem exists_spanning_orthogonal_maximal_family_of_rootSetB_even
    (B : P.RootPositiveForm ℤ) (e : Basis (I × Fin 2) ℝ M) (c : ℝ) (hc : 0 < c)
    (he : ∀ i j, B.form (e i) (e j) = if i = j then c else 0)
    (hroots : Set.range P.root = rootSetB e) :
    ∃ S : Finset ι,
      (↑S : Set ι).Pairwise (fun i j ↦ P.pairing i j = 0) ∧
      (∀ i ∈ S, ∀ j, B.rootLength j ≤ B.rootLength i) ∧
      Submodule.span ℝ (P.root '' (↑S : Set ι)) = ⊤ := by
  apply exists_spanning_orthogonal_maximal_family_of_coordinate_pairs P B e c he
  · intro p
    rw [hroots]
    refine Or.inr ⟨(p.1, 0), (p.1, 1), by simp, 1,
      (if p.2 = 0 then (1 : ℝ) else -1), Or.inl rfl, ?_, ?_⟩
    · by_cases h : p.2 = 0 <;> simp [h]
    · simp
  · intro j
    exact form_self_le_of_mem_rootSetB B.form e c hc.le
      (fun i j ↦ by by_cases hij : i = j <;> simpa [hij] using he i j)
      (by rw [← hroots]; exact Set.mem_range_self j)

omit [Fintype I] in
/-- In the standard F4 realization the long roots on two coordinate pairs
form a spanning orthogonal family of maximal-length roots.

Blueprint: root_data.spanning_orthogonal_long_families
-/
theorem exists_spanning_orthogonal_maximal_family_of_rootSetF4
    (B : P.RootPositiveForm ℤ) (e : Basis (Fin 4) ℝ M) (c : ℝ) (hc : 0 < c)
    (he : ∀ i j, B.form (e i) (e j) = if i = j then c else 0)
    (hroots : Set.range P.root = rootSetF4 e) :
    ∃ S : Finset ι,
      (↑S : Set ι).Pairwise (fun i j ↦ P.pairing i j = 0) ∧
      (∀ i ∈ S, ∀ j, B.rootLength j ≤ B.rootLength i) ∧
      Submodule.span ℝ (P.root '' (↑S : Set ι)) = ⊤ := by
  let f : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
  let e' : Basis (Fin 2 × Fin 2) ℝ M := e.reindex f.symm
  have he' : ∀ i j, B.form (e' i) (e' j) = if i = j then c else 0 := by
    intro i j
    simp only [e', Basis.reindex_apply, Equiv.symm_symm, he]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, show f i ≠ f j from fun h ↦ hij (f.injective h)]
  apply exists_spanning_orthogonal_maximal_family_of_coordinate_pairs P B e' c
    (fun i j ↦ by by_cases hij : i = j <;> simpa [hij] using he' i j)
  · intro p
    rw [hroots]
    apply Or.inl
    refine Or.inr ⟨f (p.1, 0), f (p.1, 1), ?_, 1,
      (if p.2 = 0 then (1 : ℝ) else -1), Or.inl rfl, ?_, ?_⟩
    · exact fun h ↦ (by simpa using f.injective h : False)
    · by_cases h : p.2 = 0 <;> simp [h]
    · simp [e', Basis.reindex_apply]
  · intro j
    exact form_self_le_of_mem_rootSetF4 B.form e c hc.le he
      (by rw [← hroots]; exact Set.mem_range_self j)

end Langlands.RootData
