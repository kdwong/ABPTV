import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteWeylSign
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootChambers
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Simply laced root planes and petite Weyl representations

Every plane spanned by independent roots is a Weyl translate of a plane
spanned by simple roots. In the equal-length case the roots of such a plane
are classified by their integral coordinates on those simple roots.

Home node: `unitary_shimura.petite_rank_two_relations`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

open RootPairing

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
  [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]

private theorem exists_weylGroup_pair_simple_span (b : P.Base) (x y : ι)
    (hxy : LinearIndependent ℝ ![P.root x, P.root y]) :
    ∃ (w : P.weylGroup) (i j : ι), i ∈ b.support ∧ j ∈ b.support ∧ i ≠ j ∧
      Submodule.span ℝ ({P.root x, P.root y} : Set M) =
        Submodule.span ℝ ({P.root (P.weylGroupToPerm w i),
          P.root (P.weylGroupToPerm w j)} : Set M) := by
  classical
  let U := Submodule.span ℝ ({P.root x, P.root y} : Set M)
  have hU : Submodule.span ℝ (P.root '' {k | P.root k ∈ U}) = U := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨k, hk, rfl⟩
      exact hk
    · apply Submodule.span_mono
      intro v hv
      rcases Set.mem_insert_iff.mp hv with rfl | hv
      · exact ⟨x, Submodule.subset_span (by simp), rfl⟩
      · rcases Set.mem_singleton_iff.mp hv with rfl
        exact ⟨y, Submodule.subset_span (by simp), rfl⟩
  obtain ⟨w, hw, J, hJ, hspan⟩ := exists_weyl_translate_simple_span P b U hU
  have hwle : Subgroup.closure (Equiv.reflection P '' (b.support : Set ι)) ≤ P.weylGroup := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨k, _, rfl⟩
    exact P.reflection_mem_weylGroup k
  let W := Equiv.weightHom P w
  let : Fintype J := Fintype.ofFinite J
  have hlin : LinearIndependent ℝ (fun k : J ↦ W (P.root k)) :=
    (b.linearIndepOn_root.mono hJ).map' W.toLinearMap (LinearMap.ker_eq_bot.mpr W.injective)
  have hJrange : Set.range (fun k : J ↦ W (P.root k)) =
      (fun k ↦ W (P.root k)) '' J := by
    ext v
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, k.property, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, hk⟩, rfl⟩
  have hdim := finrank_span_eq_card hlin
  rw [hJrange, ← hspan] at hdim
  have htwo : Module.finrank ℝ U = 2 := by
    have h := finrank_span_eq_card hxy
    have hr : Set.range ![P.root x, P.root y] = ({P.root x, P.root y} : Set M) :=
      Matrix.range_cons_cons_empty (P.root x) (P.root y) ![]
    rwa [hr, Fintype.card_fin] at h
  have hcard : J.toFinset.card = 2 := by rw [Set.toFinset_card, ← hdim, htwo]
  obtain ⟨i, j, hij, hpair⟩ := Finset.card_eq_two.mp hcard
  have hJpair : J = ({i, j} : Set ι) := by
    ext k
    rw [← Set.mem_toFinset, hpair]
    simp
  let w' : P.weylGroup := ⟨w, hwle hw⟩
  have hi : i ∈ J := by rw [hJpair]; simp
  have hj : j ∈ J := by rw [hJpair]; simp
  have hW (k : ι) : W (P.root k) = P.root (P.weylGroupToPerm w' k) :=
    P.weylGroup_apply_root w' k
  refine ⟨w', i, j, hJ hi, hJ hj, hij, ?_⟩
  change U = _
  rw [hspan, hJpair, Set.image_pair, hW, hW]

omit [Fintype ι] [P.IsCrystallographic] [P.IsReduced] in
private theorem exists_int_coordinates_of_mem_simple_pair_span (b : P.Base) (i j k : ι)
    (hi : i ∈ b.support) (hj : j ∈ b.support) (hij : i ≠ j)
    (hk : P.root k ∈ Submodule.span ℝ ({P.root i, P.root j} : Set M)) :
    ∃ m n : ℤ, P.root k = m • P.root i + n • P.root j := by
  classical
  obtain ⟨a, d, had⟩ := Submodule.mem_span_pair.mp hk
  obtain ⟨c, _, _, hc⟩ := b.exists_root_eq_sum_int k
  have hcoord (u v : b.support) : b.toWeightBasis.coord u (P.root v) =
      if v = u then 1 else 0 := by
    rw [← b.toWeightBasis_apply]
    simp [Module.Basis.coord_apply, Finsupp.single_apply]
  have hcoeff (u : b.support) : b.toWeightBasis.coord u (P.root k) = (c u : ℝ) := by
    rw [hc, map_sum, Finset.sum_eq_single u.val]
    · simp [hcoord]
    · intro v hv hvu
      have hne : (⟨v, hv⟩ : b.support) ≠ u := fun he ↦ hvu (congrArg Subtype.val he)
      rw [map_zsmul, show P.root v = P.root (⟨v, hv⟩ : b.support) from rfl,
        hcoord, if_neg hne, zsmul_zero]
    · exact fun h ↦ (h u.property).elim
  have hne : (⟨i, hi⟩ : b.support) ≠ ⟨j, hj⟩ := fun he ↦ hij (congrArg Subtype.val he)
  have ha : a = (c i : ℝ) := by
    rw [← hcoeff ⟨i, hi⟩, ← had, map_add, map_smul, map_smul]
    change a = a • b.toWeightBasis.coord ⟨i, hi⟩ (P.root (⟨i, hi⟩ : b.support)) +
      d • b.toWeightBasis.coord ⟨i, hi⟩ (P.root (⟨j, hj⟩ : b.support))
    rw [hcoord ⟨i, hi⟩ ⟨i, hi⟩, hcoord ⟨i, hi⟩ ⟨j, hj⟩, if_pos rfl, if_neg hne.symm]
    simp
  have hd : d = (c j : ℝ) := by
    rw [← hcoeff ⟨j, hj⟩, ← had, map_add, map_smul, map_smul]
    change d = a • b.toWeightBasis.coord ⟨j, hj⟩ (P.root (⟨i, hi⟩ : b.support)) +
      d • b.toWeightBasis.coord ⟨j, hj⟩ (P.root (⟨j, hj⟩ : b.support))
    rw [hcoord ⟨j, hj⟩ ⟨i, hi⟩, hcoord ⟨j, hj⟩ ⟨j, hj⟩, if_neg hne, if_pos rfl]
    simp
  exact ⟨c i, c j, by simpa only [ha, hd, Int.cast_smul_eq_zsmul] using had.symm⟩

variable (B : P.InvariantForm)
  (hlen : ∀ i j, B.form (P.root i) (P.root i) = B.form (P.root j) (P.root j))

omit [P.IsRootSystem] [P.IsReduced] in
include hlen in
private theorem equal_length_pairingIn_bounds (i j : ι) (hij : i ≠ j)
    (hneg : P.root i ≠ -P.root j) :
    -1 ≤ P.pairingIn ℤ i j ∧ P.pairingIn ℤ i j ≤ 1 := by
  have h := P.pairingIn_pairingIn_mem_set_of_length_eq_of_ne (hlen i j) hij hneg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  omega

omit [P.IsRootSystem] [P.IsReduced] in
include hlen in
private theorem simple_pair_pairingIn_cases (b : P.Base) (i j : ι)
    (hi : i ∈ b.support) (hj : j ∈ b.support) (hij : i ≠ j) :
    (P.pairingIn ℤ i j = 0 ∧ P.pairingIn ℤ j i = 0) ∨
      (P.pairingIn ℤ i j = -1 ∧ P.pairingIn ℤ j i = -1) := by
  have h := P.pairingIn_pairingIn_mem_set_of_length_eq_of_ne (hlen i j) hij
    (b.root_ne_neg_of_ne hi hj hij)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  have hle := b.pairingIn_le_zero_of_ne hij hi hj
  omega

include hlen in
omit [P.IsReduced] in
private theorem root_directions_in_simple_pair_span (b : P.Base) (i j k : ι)
    (hi : i ∈ b.support) (hj : j ∈ b.support) (hij : i ≠ j)
    (hk : P.root k ∈ Submodule.span ℝ ({P.root i, P.root j} : Set M)) :
    ∃ r ∈ ({i, j, P.reflectionPerm i j} : Set ι),
      P.root k = P.root r ∨ P.root k = -P.root r := by
  classical
  by_cases hki : P.root k = P.root i ∨ P.root k = -P.root i
  · exact ⟨i, by simp, hki⟩
  by_cases hkj : P.root k = P.root j ∨ P.root k = -P.root j
  · exact ⟨j, by simp, hkj⟩
  obtain ⟨m, n, hmn⟩ := exists_int_coordinates_of_mem_simple_pair_span P b i j k hi hj hij hk
  have h₁ := equal_length_pairingIn_bounds P B hlen k i
    (fun h ↦ hki (Or.inl (congrArg P.root h))) (fun h ↦ hki (Or.inr h))
  have h₂ := equal_length_pairingIn_bounds P B hlen k j
    (fun h ↦ hkj (Or.inl (congrArg P.root h))) (fun h ↦ hkj (Or.inr h))
  have he₁ : P.pairingIn ℤ k i = m * 2 + n * P.pairingIn ℤ j i := by
    simpa [P.pairingIn_same, zsmul_eq_mul] using
      (pairingIn_eq_add_of_root_eq_smul_add_smul (P := P) (S := ℤ) (j := i) hmn)
  have he₂ : P.pairingIn ℤ k j = m * P.pairingIn ℤ i j + n * 2 := by
    simpa [P.pairingIn_same, zsmul_eq_mul] using
      (pairingIn_eq_add_of_root_eq_smul_add_smul (P := P) (S := ℤ) (j := j) hmn)
  have hnot : ¬ (m = 0 ∧ n = 0) := by
    rintro ⟨hm, hn⟩
    exact P.ne_zero k (by simpa [hm, hn] using hmn)
  rcases simple_pair_pairingIn_cases P B hlen b i j hi hj hij with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · rw [hq] at he₁
    rw [hp] at he₂
    omega
  · rw [hq] at he₁
    rw [hp] at he₂
    have hcoords : (m = 1 ∧ n = 1) ∨ (m = -1 ∧ n = -1) := by omega
    have hqr : P.pairing j i = -1 := by
      rw [← P.algebraMap_pairingIn ℤ, hq]
      norm_num
    have hr : P.root (P.reflectionPerm i j) = P.root i + P.root j := by
      rw [P.root_reflectionPerm, P.reflection_apply_root, hqr, neg_one_smul, sub_neg_eq_add, add_comm]
    refine ⟨P.reflectionPerm i j, by simp, ?_⟩
    rcases hcoords with ⟨hm, hn⟩ | ⟨hm, hn⟩
    · exact Or.inl (by simpa [hm, hn, hr] using hmn)
    · exact Or.inr (by simpa [hm, hn, hr, neg_add, add_comm] using hmn)

omit [Fintype ι] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] in
private theorem weylGroup_ofIdx_eq_of_root_eq_or_neg {k r : ι}
    (h : P.root k = P.root r ∨ P.root k = -P.root r) :
    weylGroup.ofIdx P k = weylGroup.ofIdx P r := by
  let := P.indexNeg
  rcases h with h | h
  · rw [P.root.injective h]
  · have hk : k = -r := (P.root_eq_neg_iff).mp h
    rw [hk]
    apply weylGroup.ext
    intro v
    change P.reflection (-r) v = P.reflection r v
    rw [reflection_indexNeg_neg]

omit [Fintype ι] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] in
private theorem root_directions_ne_of_independent {k l r s : ι}
    (hkl : LinearIndependent ℝ ![P.root k, P.root l])
    (hk : P.root k = P.root r ∨ P.root k = -P.root r)
    (hl : P.root l = P.root s ∨ P.root l = -P.root s) : r ≠ s := by
  rintro rfl
  have hn := (linearIndependent_fin2.mp hkl).2
  rcases hk with hk | hk <;> rcases hl with hl | hl
  · exact hn 1 (by simp [hk, hl])
  · exact hn (-1) (by simp [hk, hl])
  · exact hn (-1) (by simp [hk, hl])
  · exact hn 1 (by simp [hk, hl])

private theorem closure_pair_eq_of_involutive_conj {G : Type*} [Group G] (s t u : G)
    (hs : s * s = 1) (hu : u = s * t * s) :
    Subgroup.closure ({s, u} : Set G) = Subgroup.closure ({s, t} : Set G) := by
  have hle (a b : G) (h : b = s * a * s) :
      Subgroup.closure ({s, b} : Set G) ≤ Subgroup.closure ({s, a} : Set G) := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    have hs' : s ∈ Subgroup.closure ({s, a} : Set G) := Subgroup.subset_closure (by simp)
    have ha : a ∈ Subgroup.closure ({s, a} : Set G) := Subgroup.subset_closure (by simp)
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hs'
    · rcases Set.mem_singleton_iff.mp hx with rfl
      rw [h]
      exact mul_mem (mul_mem hs' ha) hs'
  have ht : t = s * u * s := by
    rw [hu, show s * (s * t * s) * s = (s * s) * t * (s * s) by simp only [mul_assoc],
      hs, one_mul, mul_one]
  exact le_antisymm (hle t u hu) (hle u t ht)

omit [P.IsReduced] in
include hlen in
private theorem rootPairWeylSubgroup_eq_of_adjacent_in_simple_plane
    (b : P.Base) (i j k l : ι) (hi : i ∈ b.support) (hj : j ∈ b.support) (hij : i ≠ j)
    (hk : P.root k ∈ Submodule.span ℝ ({P.root i, P.root j} : Set M))
    (hl : P.root l ∈ Submodule.span ℝ ({P.root i, P.root j} : Set M))
    (hkl : AreAdjacentRoots P k l) :
    AreAdjacentRoots P i j ∧ rootPairWeylSubgroup P k l = rootPairWeylSubgroup P i j := by
  obtain ⟨r, hr, hkr⟩ := root_directions_in_simple_pair_span P B hlen b i j k hi hj hij hk
  obtain ⟨s, hs, hls⟩ := root_directions_in_simple_pair_span P B hlen b i j l hi hj hij hl
  have hrs := root_directions_ne_of_independent P hkl.1 hkr hls
  rcases simple_pair_pairingIn_cases P B hlen b i j hi hj hij with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · have hp' : P.pairing i j = 0 := by rw [← P.algebraMap_pairingIn ℤ, hp]; norm_num
    have hq' : P.pairing j i = 0 := by rw [← P.algebraMap_pairingIn ℤ, hq]; norm_num
    have href : P.reflectionPerm i j = j := P.reflectionPerm_eq_of_pairing_eq_zero hq'
    have hr' : r = i ∨ r = j := by simpa [href] using hr
    have hs' : s = i ∨ s = j := by simpa [href] using hs
    have hform : B.form (P.root r) (P.root s) = 0 := by
      rcases hr' with rfl | rfl <;> rcases hs' with rfl | rfl
      · exact (hrs rfl).elim
      · exact (B.apply_root_root_zero_iff _ _).mpr hp'
      · exact (B.apply_root_root_zero_iff _ _).mpr hq'
      · exact (hrs rfl).elim
    have hzero : B.form (P.root k) (P.root l) = 0 := by
      rcases hkr with he | he <;> rcases hls with hf | hf <;>
        rw [he, hf] <;> simp [hform]
    exact (hkl.2 ((B.apply_root_root_zero_iff _ _).mp hzero)).elim
  · have hp' : P.pairing i j = -1 := by rw [← P.algebraMap_pairingIn ℤ, hp]; norm_num
    have hq' : P.pairing j i = -1 := by rw [← P.algebraMap_pairingIn ℤ, hq]; norm_num
    refine ⟨⟨b.linearIndependent_pair_of_ne (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)
      (fun h ↦ hij (congrArg Subtype.val h)), by rw [hp']; norm_num⟩, ?_⟩
    let e := P.reflectionPerm i j
    have he : P.reflectionPerm j i = e := by
      apply P.root.injective
      simp only [e, P.root_reflectionPerm, P.reflection_apply_root, hp', hq', neg_one_smul,
        sub_neg_eq_add, add_comm]
    have hsi : weylGroup.ofIdx P e =
        weylGroup.ofIdx P i * weylGroup.ofIdx P j * weylGroup.ofIdx P i := by
      simpa only [e, weylGroupToPerm_ofIdx_apply, weylGroup.ofIdx_inv_eq] using
        weylGroup.ofIdx_weylGroupToPerm_eq_conj P (weylGroup.ofIdx P i) j
    have hsj : weylGroup.ofIdx P e =
        weylGroup.ofIdx P j * weylGroup.ofIdx P i * weylGroup.ofIdx P j := by
      simpa only [weylGroupToPerm_ofIdx_apply, he, weylGroup.ofIdx_inv_eq] using
        weylGroup.ofIdx_weylGroupToPerm_eq_conj P (weylGroup.ofIdx P j) i
    have hic := closure_pair_eq_of_involutive_conj _ _ _ (weylGroup.ofIdx_mul_self P i) hsi
    have hjc := closure_pair_eq_of_involutive_conj _ _ _ (weylGroup.ofIdx_mul_self P j) hsj
    unfold rootPairWeylSubgroup
    rw [weylGroup_ofIdx_eq_of_root_eq_or_neg P hkr, weylGroup_ofIdx_eq_of_root_eq_or_neg P hls]
    change r ∈ ({i, j, e} : Set ι) at hr
    change s ∈ ({i, j, e} : Set ι) at hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr hs
    rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl
    · exact (hrs rfl).elim
    · rfl
    · exact hic
    · rw [Set.pair_comm]
    · exact (hrs rfl).elim
    · exact hjc.trans (congrArg Subgroup.closure (Set.pair_comm _ _))
    · rw [Set.pair_comm]; exact hic
    · rw [Set.pair_comm]; exact hjc.trans (congrArg Subgroup.closure (Set.pair_comm _ _))
    · exact (hrs rfl).elim

include hlen in
/-- The reflection subgroup of any adjacent pair in a simply laced root
system is Weyl-conjugate to the reflection subgroup of an adjacent pair
in the prescribed simple base.

Blueprint: unitary_shimura.petite_rank_two_relations
-/
theorem exists_weyl_simple_pair_subgroup_of_adjacent (b : P.Base) (x y : ι)
    (hxy : AreAdjacentRoots P x y) :
    ∃ (w : P.weylGroup) (i j : ι), i ∈ b.support ∧ j ∈ b.support ∧ AreAdjacentRoots P i j ∧
      rootPairWeylSubgroup P (P.weylGroupToPerm w x) (P.weylGroupToPerm w y) =
        rootPairWeylSubgroup P i j := by
  obtain ⟨w, i, j, hi, hj, hij, hspan⟩ := exists_weylGroup_pair_simple_span P b x y hxy.1
  let W := Equiv.weightHom P (w⁻¹ : P.weylGroup).val
  have hW (k : ι) : W (P.root k) = P.root (P.weylGroupToPerm w⁻¹ k) :=
    P.weylGroup_apply_root w⁻¹ k
  have hW' (k : ι) : W (P.root (P.weylGroupToPerm w k)) = P.root k := by
    change w⁻¹ • P.root (P.weylGroupToPerm w k) = _
    rw [← P.weylGroup_apply_root w k, inv_smul_smul]
  have hmem (k : ι) (hk : P.root k ∈ Submodule.span ℝ ({P.root x, P.root y} : Set M)) :
      P.root (P.weylGroupToPerm w⁻¹ k) ∈ Submodule.span ℝ ({P.root i, P.root j} : Set M) := by
    rw [hspan] at hk
    obtain ⟨a, d, had⟩ := Submodule.mem_span_pair.mp hk
    have h := congrArg W.toLinearMap had
    change W.toLinearMap (a • P.root (P.weylGroupToPerm w i) +
      d • P.root (P.weylGroupToPerm w j)) = W.toLinearMap (P.root k) at h
    simp only [map_add, map_smul, LinearEquiv.coe_toLinearMap, hW', hW] at h
    exact Submodule.mem_span_pair.mpr ⟨a, d, h⟩
  have hvec : W.toLinearMap ∘ ![P.root x, P.root y] =
      ![P.root (P.weylGroupToPerm w⁻¹ x), P.root (P.weylGroupToPerm w⁻¹ y)] := by
    funext k
    fin_cases k <;> simp [Function.comp_apply, hW]
  have hadj : AreAdjacentRoots P (P.weylGroupToPerm w⁻¹ x) (P.weylGroupToPerm w⁻¹ y) := by
    refine ⟨?_, ?_⟩
    · rw [← hvec]
      exact hxy.1.map' W.toLinearMap (LinearMap.ker_eq_bot.mpr W.injective)
    · change P.pairing ((w⁻¹ : P.weylGroup).val.indexEquiv x)
        ((w⁻¹ : P.weylGroup).val.indexEquiv y) ≠ 0
      rw [Hom.pairing]
      exact hxy.2
  obtain ⟨hij', heq⟩ := rootPairWeylSubgroup_eq_of_adjacent_in_simple_plane P B hlen b i j
    _ _ hi hj hij (hmem x (Submodule.subset_span (by simp)))
    (hmem y (Submodule.subset_span (by simp))) hadj
  exact ⟨w⁻¹, i, j, hi, hj, hij', heq⟩

include hlen in
/-- In the simply laced case the adjacent-simple-root clause of Definition
9.1 excludes sign for every adjacent root pair.

Blueprint: unitary_shimura.petite_rank_two_relations
-/
theorem IsPetiteWeylRepresentation.not_containsRootPairSign_of_adjacent
    [FiniteDimensional ℝ M] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {b : P.Base} {ρ : Representation ℂ P.weylGroup V}
    (h : IsPetiteWeylRepresentation P b ρ) (x y : ι) (hxy : AreAdjacentRoots P x y) :
    ¬ ContainsRootPairSign P ρ x y := by
  obtain ⟨w, i, j, hi, hj, hAdj, hsub⟩ := exists_weyl_simple_pair_subgroup_of_adjacent P B hlen b x y hxy
  intro hx
  have hx' := (containsRootPairSign_weylGroupToPerm_iff P ρ w x y).mpr hx
  apply h.simple_pair P hi hj hAdj
  unfold ContainsRootPairSign at hx' ⊢
  rwa [hsub] at hx'

end Langlands.RealCoveringGroups
