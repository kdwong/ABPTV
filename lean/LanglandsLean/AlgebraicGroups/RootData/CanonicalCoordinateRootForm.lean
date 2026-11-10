import LanglandsLean.AlgebraicGroups.RootData.StandardRootSets
import Mathlib.LinearAlgebra.RootSystem.Basic
import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear
import Mathlib.LinearAlgebra.Reflection
import Mathlib.Tactic.Module

/-!
# Invariant forms in the original standard root coordinates

Home node: root_data.canonical_coordinate_root_form.
The coordinate root set implies orthogonality and equal positive basis
lengths. These form identities are conclusions, not recognition hypotheses.
Draft: verification is deferred until all remaining sources are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Module Set RootPairing
open scoped BigOperators Classical

namespace Langlands.RootData

variable {I V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem mul_eq_one_or_neg_one {a b : ℝ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

private theorem mapsTo_rootSetB_of_signed_permutation
    (e : Basis I ℝ V) (f : V →ₗ[ℝ] V) (σ : I ≃ I) (ε : I → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hf : ∀ i, f (e i) = ε i • e (σ i)) :
    MapsTo f (rootSetB e) (rootSetB e) := by
  rintro X (⟨i, a, ha, rfl⟩ | ⟨i, j, hij, a, b, ha, hb, rfl⟩)
  · left
    refine ⟨σ i, a * ε i, mul_eq_one_or_neg_one ha (hε i), ?_⟩
    rw [map_smul, hf i, smul_smul]
  · right
    refine ⟨σ i, σ j, σ.injective.ne hij, a * ε i, b * ε j,
      mul_eq_one_or_neg_one ha (hε i), mul_eq_one_or_neg_one hb (hε j), ?_⟩
    rw [map_add, map_smul, map_smul, hf i, hf j, smul_smul, smul_smul]

private theorem mapsTo_rootSetC_of_signed_permutation
    (e : Basis I ℝ V) (f : V →ₗ[ℝ] V) (σ : I ≃ I) (ε : I → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hf : ∀ i, f (e i) = ε i • e (σ i)) :
    MapsTo f (rootSetC e) (rootSetC e) := by
  rintro X (⟨i, a, ha, rfl⟩ | ⟨i, j, hij, a, b, ha, hb, rfl⟩)
  · left
    refine ⟨σ i, a * ε i, mul_eq_one_or_neg_one ha (hε i), ?_⟩
    rw [map_smul, hf i, smul_smul, mul_assoc]
  · right
    refine ⟨σ i, σ j, σ.injective.ne hij, a * ε i, b * ε j,
      mul_eq_one_or_neg_one ha (hε i), mul_eq_one_or_neg_one hb (hε j), ?_⟩
    rw [map_add, map_smul, map_smul, hf i, hf j, smul_smul, smul_smul]

private theorem mapsTo_rootSetF4_of_signed_permutation
    (e : Basis (Fin 4) ℝ V) (f : V →ₗ[ℝ] V) (σ : Fin 4 ≃ Fin 4)
    (ε : Fin 4 → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hf : ∀ i, f (e i) = ε i • e (σ i)) :
    MapsTo f (rootSetF4 e) (rootSetF4 e) := by
  rintro X (hX | ⟨a, ha, rfl⟩)
  · exact Or.inl (mapsTo_rootSetB_of_signed_permutation e f σ ε hε hf hX)
  · let b : Fin 4 → ℝ := fun j ↦ a (σ.symm j) * ε (σ.symm j)
    refine Or.inr ⟨b, fun j ↦ mul_eq_one_or_neg_one (ha _) (hε _), ?_⟩
    rw [map_smul, map_sum]
    congr 1
    apply Fintype.sum_equiv σ
    intro i
    simp only [map_smul, hf i, smul_smul, b, σ.symm_apply_apply]

private theorem axis_preReflection_basis
    (e : Basis I ℝ V) (i : I) (s : ℝ) (hs : s = 1 ∨ s = 2) (j : I) :
    preReflection (s • e i) ((2 / s) • e.coord i) (e j) =
      (if j = i then (-1 : ℝ) else 1) • e j := by
  rcases hs with rfl | rfl <;> by_cases hji : j = i
  · subst j
    simp only [preReflection_apply, LinearMap.smul_apply, Basis.coord_apply,
      Basis.repr_self_apply]
    norm_num
    module
  · have hij : i ≠ j := Ne.symm hji
    simp [preReflection_apply, Basis.coord_apply, hji, hij]
  · subst j
    simp only [preReflection_apply, LinearMap.smul_apply, Basis.coord_apply,
      Basis.repr_self_apply]
    norm_num
    module
  · have hij : i ≠ j := Ne.symm hji
    simp [preReflection_apply, Basis.coord_apply, hji, hij]

private theorem swap_preReflection_basis
    (e : Basis I ℝ V) (i j : I) (hij : i ≠ j) (k : I) :
    preReflection (e i - e j) (e.coord i - e.coord j) (e k) =
      e (Equiv.swap i j k) := by
  by_cases hki : k = i
  · subst k
    simp only [preReflection_apply, LinearMap.sub_apply, Basis.coord_apply,
      Basis.repr_self_apply, ite_true, if_neg hij,
      Equiv.swap_apply_left]
    module
  · by_cases hkj : k = j
    · subst k
      simp only [preReflection_apply, LinearMap.sub_apply, Basis.coord_apply,
        Basis.repr_self_apply, ite_true, if_neg hij.symm,
        Equiv.swap_apply_right]
      module
    · simp [preReflection_apply, Basis.coord_apply,
        hki, hkj, Ne.symm hki, Ne.symm hkj, Equiv.swap_apply_of_ne_of_ne]

private theorem exists_equal_orthogonal_coordinates_of_signed_permutations
    {ι N : Type*} [Finite ι] [Fintype I] [Nonempty I]
    [AddCommGroup N] [Module ℝ N]
    (P : RootPairing ι ℝ V N) [P.IsRootSystem]
    (B : P.InvariantForm) (hpos : ∀ r, 0 < B.form (P.root r) (P.root r))
    (e : Basis I ℝ V)
    (haxis : ∀ i, ∃ r s, (s = (1 : ℝ) ∨ s = 2) ∧ P.root r = s • e i)
    (hswap : ∀ i j, i ≠ j → ∃ r, P.root r = e i - e j)
    (hperm : ∀ (f : V →ₗ[ℝ] V) (σ : I ≃ I) (ε : I → ℝ),
      (∀ i, ε i = 1 ∨ ε i = -1) →
      (∀ i, f (e i) = ε i • e (σ i)) →
      MapsTo f (range P.root) (range P.root)) :
    ∃ c : ℝ, 0 < c ∧ ∀ i j, B.form (e i) (e j) = if i = j then c else 0 := by
  classical
  have haxisRef (i : I) : ∃ r, ∀ j,
      P.reflection r (e j) = (if j = i then (-1 : ℝ) else 1) • e j := by
    obtain ⟨r, s, hs, hr⟩ := haxis i
    let ell : Dual ℝ V := (2 / s) • e.coord i
    have hEll : ell (P.root r) = 2 := by
      rw [hr]
      rcases hs with rfl | rfl <;> norm_num [ell, Basis.coord_apply]
    have hm : MapsTo (preReflection (P.root r) ell) (range P.root) (range P.root) := by
      apply hperm _ (Equiv.refl I) (fun j ↦ if j = i then -1 else 1)
      · intro j
        split_ifs <;> norm_num
      · intro j
        rw [hr]
        exact axis_preReflection_basis e i s hs j
    have hcor : P.coroot' r = ell := by
      apply Dual.eq_of_preReflection_mapsTo (Set.finite_range P.root)
        (RootPairing.IsRootSystem.span_root_eq_top (P := P))
        (P.coroot_root_two r) _ hEll hm
      exact P.mapsTo_reflection_root r
    refine ⟨r, fun j ↦ ?_⟩
    rw [P.reflection_apply, hcor, hr]
    exact axis_preReflection_basis e i s hs j
  have hswapRef (i j : I) (hij : i ≠ j) :
      ∃ r, ∀ k, P.reflection r (e k) = e (Equiv.swap i j k) := by
    obtain ⟨r, hr⟩ := hswap i j hij
    let ell : Dual ℝ V := e.coord i - e.coord j
    have hEll : ell (P.root r) = 2 := by
      rw [hr]
      norm_num [ell, Basis.coord_apply, hij, hij.symm]
    have hm : MapsTo (preReflection (P.root r) ell) (range P.root) (range P.root) := by
      apply hperm _ (Equiv.swap i j) (fun _ ↦ 1) (fun _ ↦ Or.inl rfl)
      intro k
      rw [hr, one_smul]
      exact swap_preReflection_basis e i j hij k
    have hcor : P.coroot' r = ell := by
      apply Dual.eq_of_preReflection_mapsTo (Set.finite_range P.root)
        (RootPairing.IsRootSystem.span_root_eq_top (P := P))
        (P.coroot_root_two r) _ hEll hm
      exact P.mapsTo_reflection_root r
    refine ⟨r, fun k ↦ ?_⟩
    rw [P.reflection_apply, hcor, hr]
    exact swap_preReflection_basis e i j hij k
  have hoff (i j : I) (hij : i ≠ j) : B.form (e i) (e j) = 0 := by
    obtain ⟨r, hr⟩ := haxisRef i
    have he := B.isOrthogonal_reflection r (e i) (e j)
    rw [hr i, hr j] at he
    simp only [ite_true, if_neg hij.symm, neg_one_smul, one_smul,
      map_neg, LinearMap.neg_apply] at he
    linarith
  let i₀ : I := Classical.arbitrary I
  let c := B.form (e i₀) (e i₀)
  have hdiag (i : I) : B.form (e i) (e i) = c := by
    by_cases hi : i = i₀
    · subst i
      rfl
    · obtain ⟨r, hr⟩ := hswapRef i i₀ hi
      have he := B.isOrthogonal_reflection r (e i) (e i)
      rw [hr i, Equiv.swap_apply_left] at he
      exact he.symm
  have hc : 0 < c := by
    obtain ⟨r, s, hs, hr⟩ := haxis i₀
    have hp := hpos r
    rw [hr] at hp
    rcases hs with rfl | rfl
    · simpa only [one_smul] using hp
    · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hp
      change 0 < 2 * (2 * c) at hp
      linarith
  refine ⟨c, hc, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst j
    simpa only [ite_true] using hdiag i
  · simpa only [if_neg hij] using hoff i j hij

variable {ι N : Type*} [Finite ι] [AddCommGroup N] [Module ℝ N]

/-- The standard B root set forces the original invariant positive form
to have orthogonal coordinates of one common positive squared length.

Blueprint: root_data.canonical_coordinate_root_form
-/
theorem exists_equal_orthogonal_coordinates_of_rootSetB
    [Fintype I] [Nonempty I]
    (P : RootPairing ι ℝ V N) [P.IsRootSystem]
    (B : P.InvariantForm) (hpos : ∀ r, 0 < B.form (P.root r) (P.root r))
    (e : Basis I ℝ V) (hroots : range P.root = rootSetB e) :
    ∃ c : ℝ, 0 < c ∧ ∀ i j, B.form (e i) (e j) = if i = j then c else 0 := by
  apply exists_equal_orthogonal_coordinates_of_signed_permutations P B hpos e
  · intro i
    have hx : e i ∈ range P.root := by
      rw [hroots]
      exact Or.inl ⟨i, 1, Or.inl rfl, by rw [one_smul]⟩
    obtain ⟨r, hr⟩ := hx
    exact ⟨r, 1, Or.inl rfl, by simpa only [one_smul] using hr⟩
  · intro i j hij
    have hx : e i - e j ∈ range P.root := by
      rw [hroots]
      exact Or.inr ⟨i, j, hij, 1, -1, Or.inl rfl, Or.inr rfl,
        by simp only [one_smul, neg_one_smul, sub_eq_add_neg]⟩
    exact hx
  · intro f σ ε hε hf
    rw [hroots]
    exact mapsTo_rootSetB_of_signed_permutation e f σ ε hε hf

/-- The standard C root set forces the original invariant positive form
to have orthogonal coordinates of one common positive squared length.

Blueprint: root_data.canonical_coordinate_root_form
-/
theorem exists_equal_orthogonal_coordinates_of_rootSetC
    [Fintype I] [Nonempty I]
    (P : RootPairing ι ℝ V N) [P.IsRootSystem]
    (B : P.InvariantForm) (hpos : ∀ r, 0 < B.form (P.root r) (P.root r))
    (e : Basis I ℝ V) (hroots : range P.root = rootSetC e) :
    ∃ c : ℝ, 0 < c ∧ ∀ i j, B.form (e i) (e j) = if i = j then c else 0 := by
  apply exists_equal_orthogonal_coordinates_of_signed_permutations P B hpos e
  · intro i
    have hx : (2 : ℝ) • e i ∈ range P.root := by
      rw [hroots]
      exact Or.inl ⟨i, 1, Or.inl rfl, by rw [mul_one]⟩
    obtain ⟨r, hr⟩ := hx
    exact ⟨r, 2, Or.inr rfl, hr⟩
  · intro i j hij
    have hx : e i - e j ∈ range P.root := by
      rw [hroots]
      exact Or.inr ⟨i, j, hij, 1, -1, Or.inl rfl, Or.inr rfl,
        by simp only [one_smul, neg_one_smul, sub_eq_add_neg]⟩
    exact hx
  · intro f σ ε hε hf
    rw [hroots]
    exact mapsTo_rootSetC_of_signed_permutation e f σ ε hε hf

/-- The standard F4 root set forces the original invariant positive form
to have orthogonal coordinates of one common positive squared length.

Blueprint: root_data.canonical_coordinate_root_form
-/
theorem exists_equal_orthogonal_coordinates_of_rootSetF4
    (P : RootPairing ι ℝ V N) [P.IsRootSystem]
    (B : P.InvariantForm) (hpos : ∀ r, 0 < B.form (P.root r) (P.root r))
    (e : Basis (Fin 4) ℝ V) (hroots : range P.root = rootSetF4 e) :
    ∃ c : ℝ, 0 < c ∧ ∀ i j, B.form (e i) (e j) = if i = j then c else 0 := by
  classical
  obtain ⟨c, hc, hform⟩ :=
    exists_equal_orthogonal_coordinates_of_signed_permutations P B hpos e
      (by
        intro i
        have hx : e i ∈ range P.root := by
          rw [hroots]
          exact Or.inl (Or.inl ⟨i, 1, Or.inl rfl, by rw [one_smul]⟩)
        obtain ⟨r, hr⟩ := hx
        exact ⟨r, 1, Or.inl rfl, by simpa only [one_smul] using hr⟩)
      (by
        intro i j hij
        have hx : e i - e j ∈ range P.root := by
          rw [hroots]
          exact Or.inl (Or.inr ⟨i, j, hij, 1, -1, Or.inl rfl, Or.inr rfl,
            by simp only [one_smul, neg_one_smul, sub_eq_add_neg]⟩)
        exact hx)
      (by
        intro f σ ε hε hf
        rw [hroots]
        exact mapsTo_rootSetF4_of_signed_permutation e f σ ε hε hf)
  refine ⟨c, hc, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · simpa only [if_pos hij] using hform i j
  · simpa only [if_neg hij] using hform i j

private theorem canonical_form_pos
    (P : RootPairing ι ℝ V N) [P.IsCrystallographic] [Fintype ι] (r : ι) :
    0 < (P.posRootForm ℤ).form (P.root r) (P.root r) := by
  obtain ⟨n, hn, he⟩ := (P.posRootForm ℤ).exists_pos_eq r
  rw [← he]
  change (0 : ℝ) < (n : ℝ)
  exact_mod_cast hn

/-- In standard B coordinates, the canonical root form supplies its
orthogonality and common positive squared length without another premise.

Blueprint: root_data.canonical_coordinate_root_form
-/
theorem exists_canonical_equal_orthogonal_coordinates_of_rootSetB
    [Fintype I] [Nonempty I] [Fintype ι]
    (P : RootPairing ι ℝ V N) [P.IsRootSystem] [P.IsCrystallographic]
    (e : Basis I ℝ V) (hroots : range P.root = rootSetB e) :
    ∃ c : ℝ, 0 < c ∧ ∀ i j,
      (P.posRootForm ℤ).form (e i) (e j) = if i = j then c else 0 :=
  exists_equal_orthogonal_coordinates_of_rootSetB P (P.posRootForm ℤ).toInvariantForm
    (canonical_form_pos P) e hroots

/-- The canonical root form satisfies the required identities in the
original standard C coordinates.

Blueprint: root_data.canonical_coordinate_root_form
-/
theorem exists_canonical_equal_orthogonal_coordinates_of_rootSetC
    [Fintype I] [Nonempty I] [Fintype ι]
    (P : RootPairing ι ℝ V N) [P.IsRootSystem] [P.IsCrystallographic]
    (e : Basis I ℝ V) (hroots : range P.root = rootSetC e) :
    ∃ c : ℝ, 0 < c ∧ ∀ i j,
      (P.posRootForm ℤ).form (e i) (e j) = if i = j then c else 0 :=
  exists_equal_orthogonal_coordinates_of_rootSetC P (P.posRootForm ℤ).toInvariantForm
    (canonical_form_pos P) e hroots

/-- The canonical root form satisfies the required identities in the
original standard F4 coordinates.

Blueprint: root_data.canonical_coordinate_root_form
-/
theorem exists_canonical_equal_orthogonal_coordinates_of_rootSetF4
    [Fintype ι] (P : RootPairing ι ℝ V N) [P.IsRootSystem] [P.IsCrystallographic]
    (e : Basis (Fin 4) ℝ V) (hroots : range P.root = rootSetF4 e) :
    ∃ c : ℝ, 0 < c ∧ ∀ i j,
      (P.posRootForm ℤ).form (e i) (e j) = if i = j then c else 0 :=
  exists_equal_orthogonal_coordinates_of_rootSetF4 P (P.posRootForm ℤ).toInvariantForm
    (canonical_form_pos P) e hroots

end Langlands.RootData
