import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalWeylComparison

/-! # Petite representations for the classical Weyl groups -/

noncomputable section

open Function Set Module RootPairing

namespace Langlands.RealCoveringGroups
open ClassicalWeylCoordinates

section Classification

open Equiv

variable {ι M N V : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
  [FiniteDimensional ℝ M] [AddCommGroup N] [Module ℝ N] [AddCommGroup V] [Module ℂ V]
  {P : RootPairing ι ℝ M N} [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {ρ : Representation ℂ P.weylGroup V} [Representation.IsIrreducible ρ]

omit [Fintype ι] [FiniteDimensional ℝ M] [P.IsRootSystem] [P.IsReduced] in
private theorem adjacent_of_cartan_ne_zero {i j : b.support} (hij : i ≠ j)
    (h : b.cartanMatrix i j ≠ 0) : AreAdjacentRoots P i j :=
  ⟨b.linearIndependent_pair_of_ne hij, fun hzero ↦ h
    (b.cartanMatrix_apply_eq_zero_iff_pairing.mpr hzero)⟩

omit [Fintype ι] [FiniteDimensional ℝ M] [P.IsRootSystem] [P.IsReduced] in
/-- In a labelled type A base, adjacent roots have consecutive indices. -/
theorem typeA_adjacent_indices {n : ℕ} (e : b.support ≃ Fin n)
    (he : ∀ i j, b.cartanMatrix i j = CartanMatrix.A n (e i) (e j))
    {i j : b.support} (h : AreAdjacentRoots P i j) :
    (e i).val + 1 = (e j).val ∨ (e j).val + 1 = (e i).val := by
  have hij : i ≠ j := by
    intro heq
    subst j
    have hn := h.1.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
    exact hn (by simp)
  have hne : e i ≠ e j := e.injective.ne hij
  have hn : b.cartanMatrix i j ≠ 0 := fun hz ↦
    h.2 (b.cartanMatrix_apply_eq_zero_iff_pairing.mp hz)
  rw [he i j] at hn
  by_contra! hc
  simp [CartanMatrix.A, Matrix.of_apply, hne, hc.1, hc.2] at hn

private theorem consecutive_triangle {n : ℕ} (hn : 2 ≤ n) :
    ∃ i j : Fin n, i.val = 0 ∧ j.val = 1 ∧
      i.succ = j.castSucc ∧ i.succ ≠ i.castSucc ∧ i.succ ≠ j.succ ∧
      i.castSucc ≠ j.succ := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  refine ⟨i, j, rfl, rfl, ?_, ?_, ?_, ?_⟩
  all_goals simp [Fin.ext_iff, i, j]

/-- The type A petite classification holds for the Weyl identification
that sends the specified successive transpositions to the simple reflections. -/
theorem petiteWeylRepresentation_typeA_of_weylEquiv {n : ℕ}
    (e : b.support ≃ Fin n) (he : ∀ i j, b.cartanMatrix i j = CartanMatrix.A n (e i) (e j))
    (q : Perm (Fin (n + 1)) ≃* P.weylGroup)
    (hq : ∀ i : b.support, q (swap (e i).castSucc (e i).succ) = weylGroup.ofIdx P i)
    (hρ : IsPetiteWeylRepresentation P b ρ) :
    Nonempty (Representation.Equiv (ρ.comp q.toMonoidHom)
        (Representation.trivial ℂ (Perm (Fin (n + 1))) ℂ)) ∨
      ∃ j, 2 * (j + 1) ≤ n + 1 ∧ Nonempty (Representation.Equiv
        (ρ.comp q.toMonoidHom) (twoRowDeletionKernel (ι := Fin (n + 1)) j).toRepresentation) := by
  simpa only [Fintype.card_fin] using
    (petiteWeylRepresentation_trivial_or_twoRow hρ q (fun hcard ↦ by
      have hn' := hcard
      rw [Fintype.card_fin] at hn'
      have hn : 2 ≤ n := by omega
      obtain ⟨i, j, hi, hj, hmid, hab, hac, hbc⟩ := consecutive_triangle hn
      let u := e.symm i
      let v := e.symm j
      have hu : e u = i := e.apply_symm_apply i
      have hv : e v = j := e.apply_symm_apply j
      have huv : u ≠ v := fun hx ↦ by
        have heq := congrArg (fun w ↦ (e w).val) hx
        rw [hu, hv, hi, hj] at heq
        omega
      refine ⟨i.succ, i.castSucc, j.succ, u, v, hab, hac, hbc, u.2, v.2,
        adjacent_of_cartan_ne_zero huv ?_, ?_, ?_⟩
      · rw [he, hu, hv]
        have hne : i ≠ j := fun hx ↦ by omega
        simp [CartanMatrix.A, Matrix.of_apply, hne, hi, hj]
      · rw [swap_comm i.succ i.castSucc]
        simpa only [hu] using hq u
      · have heq := hq v
        rw [hv, ← hmid] at heq
        exact heq))

/-- Proposition 9.2 for type A, with the original petite hypothesis.

Blueprint: unitary_shimura.petite_classical_classification
-/
theorem petiteWeylRepresentation_typeA {n : ℕ} (h : TauCeti.HasCartanType P b (.A n))
    (hρ : IsPetiteWeylRepresentation P b ρ) :
    ∃ q : Perm (Fin (n + 1)) ≃* P.weylGroup,
      Nonempty (Representation.Equiv (ρ.comp q.toMonoidHom)
        (Representation.trivial ℂ (Perm (Fin (n + 1))) ℂ)) ∨
      ∃ j, 2 * (j + 1) ≤ n + 1 ∧ Nonempty (Representation.Equiv
        (ρ.comp q.toMonoidHom) (twoRowDeletionKernel (ι := Fin (n + 1)) j).toRepresentation) := by
  obtain ⟨e, he⟩ : ∃ e : b.support ≃ Fin n,
      ∀ i j, b.cartanMatrix i j = CartanMatrix.A n (e i) (e j) := h
  obtain ⟨q, hq⟩ := exists_weylEquiv_typeA P b (n := n) e he
  exact ⟨q, petiteWeylRepresentation_typeA_of_weylEquiv e he q hq hρ⟩

/-- The simple reflections in the signed permutation realization of type B.

Blueprint: unitary_shimura.orthogonal_weyl_petiteness
-/
abbrev typeBStandardSimpleReflection (n : ℕ) (i : Fin (n + 1)) :
    SignedPermutation (Fin (n + 1)) := signedChain n i

/-- The simple reflections in the even signed permutation realization of type D.

Blueprint: unitary_shimura.orthogonal_weyl_petiteness
-/
abbrev typeDStandardSimpleReflection (n : ℕ) (i : Fin (n + 2)) :
    evenSignedPermutation (ι := Fin (n + 2)) := evenChain n i

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The coordinate type D root set has its ordered base and the
coordinate Weyl identification sends each designated simple even
signed permutation to its simple reflection.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem exists_typeD_base_with_signed_reflections
    [FiniteDimensional ℝ M] {n : ℕ} (hn : 3 ≤ n + 2)
    (e : Basis (Fin (n + 2)) ℝ M) (hroots : range P.root = Langlands.RootData.rootSetD e) :
    ∃ (b : P.Base) (s : b.support ≃ Fin (n + 2)),
      (∀ i j, b.cartanMatrix i j = CartanMatrix.D (n + 2) (s i) (s j)) ∧
      ∀ i : b.support, evenSignedPermutationWeylEquiv_of_rootSetD P e hroots
        (typeDStandardSimpleReflection n (s i)) = weylGroup.ofIdx P i := by
  classical
  let F := e.equivFun
  let g (k : Fin (n + 2)) := F.symm (evenRoot n k)
  let C := AddSubmonoid.closure (range g)
  let last := Fin.last (n + 1)
  have hunit (i : Fin (n + 2)) : F.symm (unitVector i) = e i := by
    apply F.injective
    rw [F.apply_symm_apply]
    ext j
    change unitVector i j = e.equivFun (e i) j
    simp only [unitVector, Pi.single_apply, Basis.equivFun_self, eq_comm]
  have hstep (i : Fin (n + 1)) : g i.castSucc = e i.castSucc - e i.succ := by
    simp only [g, evenRoot, Fin.lastCases_castSucc, chainRoot, difference, map_sub, hunit]
  have hfork : g last = e (penultimate n) + e last := by
    simp only [g, last, evenRoot, Fin.lastCases_last, forkRoot, map_add, hunit]
  have hdiff : ∀ (m : ℕ) (q : Fin (n + 2)), q.val = m →
      ∀ p : Fin (n + 2), p.val ≤ m → e p - e q ∈ C := by
    intro m
    induction m with
    | zero =>
      intro q hq p hp
      have he : p = q := Fin.ext (by omega)
      simpa only [he, sub_self] using C.zero_mem
    | succ m ih =>
      intro q hq p hp
      by_cases he : p = q
      · simpa only [he, sub_self] using C.zero_mem
      have hne : p.val ≠ q.val := fun hz ↦ he (Fin.ext hz)
      let i : Fin (n + 1) := ⟨m, by have h := q.isLt; omega⟩
      have hi : i.succ = q := Fin.ext hq.symm
      have hm : e i.castSucc - e i.succ ∈ C := by
        rw [← hstep]
        exact AddSubmonoid.subset_closure (mem_range_self i.castSucc)
      have h := C.add_mem (ih i.castSucc rfl p (by omega)) hm
      rwa [sub_add_sub_cancel, hi] at h
  have hsum (i j : Fin (n + 2)) (hij : i < j) : e i + e j ∈ C := by
    have hi : i.val ≤ (penultimate n).val := by
      have hj := j.isLt
      have hlt : i.val < j.val := hij
      dsimp [penultimate]
      omega
    have hj : j.val ≤ last.val := by
      have hj := j.isLt
      dsimp [last]
      omega
    have hf : e (penultimate n) + e last ∈ C := by
      rw [← hfork]
      exact AddSubmonoid.subset_closure (mem_range_self last)
    have h := C.add_mem (C.add_mem (hdiff _ _ rfl i hi) (hdiff _ _ rfl j hj)) hf
    rw [show (e i - e (penultimate n)) + (e j - e last) + (e (penultimate n) + e last) =
      e i + e j by abel] at h
    exact h
  have hpositive (α : ι) : P.root α ∈ C ∨ -P.root α ∈ C := by
    obtain ⟨i, j, hij, ε, δ, hε, hδ, h⟩ := hroots ▸ mem_range_self α
    rw [h]
    have hab (p q : Fin (n + 2)) : e p - e q ∈ C ∨ -(e p - e q) ∈ C := by
      rcases le_total p.val q.val with hp | hp
      · exact Or.inl (hdiff _ _ rfl p hp)
      · exact Or.inr (by simpa only [neg_sub] using hdiff _ _ rfl q hp)
    have hab' : e i + e j ∈ C := by
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact hsum i j hlt
      · simpa only [add_comm] using hsum j i hlt
    rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl
    · exact Or.inl (by simpa only [one_smul] using hab')
    · simpa only [one_smul, neg_one_smul, sub_eq_add_neg] using hab i j
    · simpa only [one_smul, neg_one_smul, sub_eq_add_neg, add_comm] using hab j i
    · exact Or.inr (by simpa only [neg_one_smul, ← neg_add, neg_neg] using hab')
  have hspan : (⊤ : Submodule ℝ M) ≤ Submodule.span ℝ (range g) := by
    have hC : C ≤ (Submodule.span ℝ (range g)).toAddSubmonoid :=
      AddSubmonoid.closure_le.mpr Submodule.subset_span
    rw [← RootPairing.IsRootSystem.span_root_eq_top (P := P), Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    rcases hpositive α with h | h
    · exact hC h
    · change P.root α ∈ Submodule.span ℝ (range g)
      have h' : -P.root α ∈ Submodule.span ℝ (range g) := hC h
      simpa only [neg_neg] using (Submodule.span ℝ (range g)).neg_mem h'
  have hLI : LinearIndependent ℝ g :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan (finrank_eq_card_basis e).symm
  have hrange (k : Fin (n + 2)) : g k ∈ range P.root := by
    rw [hroots]
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · rw [show g (Fin.last (n + 1)) = e (penultimate n) + e last from hfork]
      exact ⟨penultimate n, last, castSucc_ne_succ (Fin.last n), 1, 1,
        Or.inl rfl, Or.inl rfl, by simp⟩
    · rw [hstep]
      exact ⟨i.castSucc, i.succ, castSucc_ne_succ i, 1, -1,
        Or.inl rfl, Or.inr rfl, by simp [sub_eq_add_neg]⟩
  choose α hα using hrange
  let a : Fin (n + 2) ↪ ι := ⟨α, fun i j h ↦ hLI.injective
    ((hα i).symm.trans ((congrArg P.root h).trans (hα j)))⟩
  have haRoot (k : Fin (n + 2)) : P.root (a k) = g k := hα k
  have ha : P.root ∘ a = g := funext haRoot
  have hC : P.root '' range a = range g := by
    rw [← ha, range_comp]
  let b₀ := RootPairing.Base.mk' P (range a)
    ((linearIndepOn_range_iff a.injective P.root).mpr (ha.symm ▸ hLI))
    (by intro α; rw [hC]; exact hpositive α)
  have hsupport : (b₀.support : Set ι) = range a := by simp [b₀, RootPairing.Base.mk']
  let t : Fin (n + 2) ≃ b₀.support :=
    (Equiv.ofInjective a a.injective).trans (Equiv.setCongr hsupport.symm)
  have ht (i : b₀.support) : a (t.symm i) = (i : ι) :=
    congrArg Subtype.val (t.apply_symm_apply i)
  let w := evenSignedPermutationWeylEquiv_of_rootSetD P e hroots
  let l (k : Fin (n + 2)) := (evenCoroot n k).comp F.toLinearMap
  have hpre (k : Fin (n + 2)) :
      preReflection (P.root (a k)) (l k) =
        (signedBasisLinearEquiv e (evenChain n k) : M →ₗ[ℝ] M) := by
    ext y
    apply F.injective
    rw [preReflection_apply, map_sub, map_smul, haRoot]
    change F y - evenCoroot n k (F y) • F (F.symm (evenRoot n k)) =
      F (F.symm (evenCoordinates _ (evenChain n k) (F y)))
    simp only [F.apply_symm_apply]
    exact (evenChain_action n k (F y)).symm
  have hc (k : Fin (n + 2)) : P.coroot' (a k) = l k := by
    apply Dual.eq_of_preReflection_mapsTo (finite_range P.root)
      (RootPairing.IsRootSystem.span_root_eq_top (P := P))
      (P.coroot_root_two (a k)) (P.mapsTo_reflection_root (a k))
    · change evenCoroot n k (F (P.root (a k))) = 2
      rw [haRoot]
      change evenCoroot n k (F (F.symm (evenRoot n k))) = 2
      rw [F.apply_symm_apply, evenCartan n (by omega)]
      simp [CartanMatrix.D]
    · rw [hpre]
      rintro _ ⟨β, rfl⟩
      exact ⟨P.weylGroupToPerm (w (evenChain n k)) β, by
        rw [← P.weylGroup_apply_root]
        change (RootPairing.Equiv.weightHom P ((w (evenChain n k) : P.weylGroup) : P.Aut))
          (P.root β) = (signedBasisLinearEquiv e (evenChain n k)) (P.root β)
        rw [evenSignedPermutationWeylEquiv_of_rootSetD_weight]⟩
  refine ⟨b₀, t.symm, ?_, ?_⟩
  · intro i j
    apply FaithfulSMul.algebraMap_injective ℤ ℝ
    rw [RootPairing.Base.cartanMatrix, b₀.algebraMap_cartanMatrixIn_apply ℤ,
      ← P.root_coroot'_eq_pairing, ← ht i, ← ht j, hc, haRoot]
    change evenCoroot n (t.symm j) (F (F.symm (evenRoot n (t.symm i)))) = _
    rw [F.apply_symm_apply]
    exact evenCartan n (by omega) (t.symm i) (t.symm j)
  · intro i
    change w (evenChain n (t.symm i)) = weylGroup.ofIdx P (i : ι)
    rw [← ht i]
    apply Subtype.ext
    apply RootPairing.Equiv.weightHom_injective P
    have hReflection (j : ι) :
        RootPairing.Equiv.weightHom P (weylGroup.ofIdx P j : P.Aut) = P.reflection j :=
      RootPairing.Equiv.reflection_weightEquiv P j
    rw [evenSignedPermutationWeylEquiv_of_rootSetD_weight, hReflection]
    apply LinearEquiv.toLinearMap_inj.mp
    rw [← hpre]
    exact LinearMap.ext fun X ↦ by simp only [preReflection_apply, LinearEquiv.coe_coe,
      RootPairing.reflection_apply, hc]

/-- In the coordinate base in rank at least three, the first two
unsigned simple reflections exclude the sign of a triple. -/
theorem typeD_excludesTripleSign_of_standardBase
    {n : ℕ} (hn : 3 ≤ n + 2) (s : b.support ≃ Fin (n + 2))
    (hC : ∀ i j, b.cartanMatrix i j = CartanMatrix.D (n + 2) (s i) (s j))
    (q : evenSignedPermutation (ι := Fin (n + 2)) ≃* P.weylGroup)
    (hq : ∀ i : b.support, q (typeDStandardSimpleReflection n (s i)) = weylGroup.ofIdx P i)
    (hρ : IsPetiteWeylRepresentation P b ρ) :
    ExcludesTripleSign ((ρ.comp q.toMonoidHom).comp
      (evenSignedUnsigned (I := Fin (n + 2)))) := by
  obtain ⟨i, j, hi, hj, hij, h₁, h₂, h₃⟩ := consecutive_triangle (n := n + 1) (by omega)
  let u := s.symm i.castSucc
  let v := s.symm j.castSucc
  have hu : s u = i.castSucc := s.apply_symm_apply _
  have hv : s v = j.castSucc := s.apply_symm_apply _
  have hne : i.castSucc ≠ j.castSucc := fun h ↦ by
    have hh := congrArg Fin.val h
    simp only [Fin.val_castSucc, hi, hj] at hh
    omega
  have huv : u ≠ v := fun h ↦ hne (hu.symm.trans ((congrArg s h).trans hv))
  have hAdj : AreAdjacentRoots P (u : ι) (v : ι) := adjacent_of_cartan_ne_zero huv (by
    have huc : (s u).val = 0 := by rw [hu]; exact hi
    have hvc : (s v).val = 1 := by rw [hv]; exact hj
    have hu₀ : s u = ⟨0, by omega⟩ := Fin.ext huc
    have hv₁ : s v = ⟨1, by omega⟩ := Fin.ext hvc
    rw [hC, hu₀, hv₁]
    by_cases hsmall : n = 1
    · subst n
      norm_num [CartanMatrix.D]
    · have hlarge : 1 + 2 < n + 2 := by omega
      have hnonzero : ¬n + 2 ≤ 2 := by omega
      have hlt : 1 < n := by omega
      norm_num [CartanMatrix.D, hlarge, hnonzero, hlt])
  have hu' : q (evenSignedUnsigned (Equiv.swap i.succ i.castSucc)) =
      weylGroup.ofIdx P u := by
    rw [Equiv.swap_comm i.succ i.castSucc]
    have H := hq u
    rw [hu, typeDStandardSimpleReflection, evenChain, Fin.lastCases_castSucc] at H
    exact H
  have hv' : q (evenSignedUnsigned (Equiv.swap i.succ j.succ)) =
      weylGroup.ofIdx P v := by
    rw [hij]
    have H := hq v
    rw [hv, typeDStandardSimpleReflection, evenChain, Fin.lastCases_castSucc] at H
    exact H
  apply excludesTripleSign_of_single_triple _ h₁ h₂ h₃
  intro x hx hy
  by_contra hnz
  exact (IsPetiteWeylRepresentation.simple_pair P hρ u.property v.property hAdj)
    ((containsRootPairSign_iff_exists_eigenvector P ρ u v).mpr
      ⟨x, hnz, by simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hu'] using hx,
        by simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hv'] using hy⟩)

/-- The type B and C classification with the values of the coordinate
isomorphism on the simple reflections.

Blueprint: unitary_shimura.petite_classical_classification
-/
theorem petiteWeylRepresentation_typeBC_with_simple_reflections
    {n : ℕ} {t : TauCeti.DynkinType}
    (ht : t = .B (n + 1) ∨ t = .C (n + 1))
    (e' : b.support ≃ Fin t.rank)
    (he' : ∀ i j, b.cartanMatrix i j = t.cartanMatrix (e' i) (e' j))
    (hρ : IsPetiteWeylRepresentation P b ρ) :
    let hn : t.rank = n + 1 := by rcases ht with rfl | rfl <;> rfl
    ∃ q : SignedPermutation (Fin (n + 1)) ≃* P.weylGroup,
      (∀ i : b.support, q (typeBStandardSimpleReflection n (finCongr hn (e' i))) =
        weylGroup.ofIdx P i) ∧
      (Nonempty (Representation.Equiv (ρ.comp q.toMonoidHom)
        (Representation.trivial ℂ (SignedPermutation (Fin (n + 1))) ℂ)) ∨
      (∃ j, 2 * (j + 1) ≤ n + 1 ∧ Nonempty (Representation.Equiv (ρ.comp q.toMonoidHom)
        ((twoRowDeletionKernel (ι := Fin (n + 1)) j).toRepresentation.comp
          SemidirectProduct.rightHom))) ∨
      ∃ k, k ≤ n + 1 ∧ Nonempty (Representation.Equiv (ρ.comp q.toMonoidHom)
        (signedSubsetRepresentation (ι := Fin (n + 1)) k))) := by
  intro hn
  let e := e'.trans (finCongr hn)
  have he (i j : b.support) :
      b.cartanMatrix i j =
        t.cartanMatrix ((finCongr hn).symm (e i)) ((finCongr hn).symm (e j)) := by
    simpa only [e, Equiv.trans_apply, Equiv.symm_apply_apply] using he' i j
  obtain ⟨q, hq⟩ : ∃ q : SignedPermutation (Fin (n + 1)) ≃* P.weylGroup,
      ∀ i : b.support, q (signedChain n (e i)) = weylGroup.ofIdx P i := by
    have hp (i j : b.support) := pairing_eq_of_hasCartanType P b e' he' i j
    rcases ht with rfl | rfl
    · apply exists_weylEquiv_signedChain P b e 1 2 (by norm_num) (by norm_num)
      intro i j
      rw [signedCartanB, hp]
      rfl
    · apply exists_weylEquiv_signedChain P b e 2 1 (by norm_num) (by norm_num)
      intro i j
      rw [signedCartanC, hp]
      rfl
  refine ⟨q, hq, ?_⟩
  simpa only [Fintype.card_fin] using
    (petiteWeylRepresentation_signed_trivial_or_twoRow_or_subset hρ q (fun hcard ↦ by
      have hn' := hcard
      rw [Fintype.card_fin] at hn'
      have hn : 2 ≤ n := by omega
      obtain ⟨i, j, hi, hj, hmid, hab, hac, hbc⟩ := consecutive_triangle hn
      let u := e.symm i.castSucc
      let v := e.symm j.castSucc
      have hu : e u = i.castSucc := e.apply_symm_apply _
      have hv : e v = j.castSucc := e.apply_symm_apply _
      have hne : i.castSucc ≠ j.castSucc := fun hx ↦ by
        have heq := congrArg Fin.val hx
        simp only [Fin.val_castSucc, hi, hj] at heq
        omega
      have huv : u ≠ v := fun hx ↦ hne (hu.symm.trans ((congrArg e hx).trans hv))
      refine ⟨i.succ, i.castSucc, j.succ, u, v, hab, hac, hbc, u.2, v.2,
        adjacent_of_cartan_ne_zero huv ?_, ?_, ?_⟩
      · rw [he, hu, hv]
        rcases ht with rfl | rfl
        · change CartanMatrix.B (n + 1) i.castSucc j.castSucc ≠ 0
          have hn'' : 1 ≠ n := by omega
          simp [CartanMatrix.B, Matrix.of_apply, hne, hi, hj, hn'']
        · change CartanMatrix.C (n + 1) i.castSucc j.castSucc ≠ 0
          simp [CartanMatrix.C, Matrix.of_apply, hne, hi, hj]
      · rw [swap_comm i.succ i.castSucc]
        simpa [hu, signedChain, unsignedSwap] using hq u
      · have heq := hq v
        rw [hv, signedChain, Fin.lastCases_castSucc, unsignedSwap, ← hmid] at heq
        exact heq) (fun hcard ↦ by
      have hn' := hcard
      rw [Fintype.card_fin] at hn'
      have hn : 1 ≤ n := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      let i := Fin.last m
      let u := e.symm i.castSucc
      let v := e.symm (Fin.last (m + 1))
      have hu : e u = i.castSucc := e.apply_symm_apply _
      have hv : e v = Fin.last (m + 1) := e.apply_symm_apply _
      have hab : i.castSucc ≠ i.succ := castSucc_ne_succ i
      have hne : i.castSucc ≠ Fin.last (m + 1) := by simpa only [Fin.succ_last, i] using hab
      have huv : u ≠ v := fun hx ↦ hne (hu.symm.trans ((congrArg e hx).trans hv))
      refine ⟨i.castSucc, Fin.last (m + 1), u, v, hne, u.2, v.2,
        adjacent_of_cartan_ne_zero huv ?_, ?_, ?_⟩
      · rw [he, hu, hv]
        rcases ht with rfl | rfl
        · change CartanMatrix.B (m + 2) i.castSucc (Fin.last (m + 1)) ≠ 0
          simp [CartanMatrix.B, Matrix.of_apply, hne, i]
        · change CartanMatrix.C (m + 2) i.castSucc (Fin.last (m + 1)) ≠ 0
          simp [CartanMatrix.C, Matrix.of_apply, hne, i]
      · simpa [hu, signedChain, unsignedSwap, Fin.succ_last, i] using hq u
      · simpa [hv, signedChain, lastFlip] using hq v))

/-- Proposition 9.2 for types B and C, with the original petite hypothesis.

Blueprint: unitary_shimura.petite_classical_classification
-/
theorem petiteWeylRepresentation_typeBC {n : ℕ} {t : TauCeti.DynkinType}
    (ht : t = .B (n + 1) ∨ t = .C (n + 1)) (h : TauCeti.HasCartanType P b t)
    (hρ : IsPetiteWeylRepresentation P b ρ) :
    ∃ q : SignedPermutation (Fin (n + 1)) ≃* P.weylGroup,
      Nonempty (Representation.Equiv (ρ.comp q.toMonoidHom)
        (Representation.trivial ℂ (SignedPermutation (Fin (n + 1))) ℂ)) ∨
      (∃ j, 2 * (j + 1) ≤ n + 1 ∧ Nonempty (Representation.Equiv (ρ.comp q.toMonoidHom)
        ((twoRowDeletionKernel (ι := Fin (n + 1)) j).toRepresentation.comp
          SemidirectProduct.rightHom))) ∨
      ∃ k, k ≤ n + 1 ∧ Nonempty (Representation.Equiv (ρ.comp q.toMonoidHom)
        (signedSubsetRepresentation (ι := Fin (n + 1)) k)) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨q, _, hq⟩ := petiteWeylRepresentation_typeBC_with_simple_reflections ht e he hρ
  exact ⟨q, hq⟩

/-- The type D classification with the values of the even signed
coordinate isomorphism on the simple reflections.

Blueprint: unitary_shimura.petite_classical_classification
-/
theorem petiteWeylRepresentation_typeD_with_simple_reflections {n : ℕ} (hn : 4 ≤ n + 2)
    (e : b.support ≃ Fin (n + 2))
    (he : ∀ i j, b.cartanMatrix i j = CartanMatrix.D (n + 2) (e i) (e j))
    (hρ : IsPetiteWeylRepresentation P b ρ) :
    ∃ q : evenSignedPermutation (ι := Fin (n + 2)) ≃* P.weylGroup,
      (∀ i : b.support, q (typeDStandardSimpleReflection n (e i)) = weylGroup.ofIdx P i) ∧
      let H := evenSignedPermutation (ι := Fin (n + 2))
      let R := ρ.comp q.toMonoidHom
      Nonempty (Representation.Equiv R (Representation.trivial ℂ H ℂ)) ∨
        (∃ j, 2 * (j + 1) ≤ n + 2 ∧ Nonempty (Representation.Equiv R
          ((twoRowDeletionKernel (ι := Fin (n + 2)) j).toRepresentation.comp
            (SemidirectProduct.rightHom.comp H.subtype)))) ∨
        ∃ k, k ≤ n + 2 ∧
          ((2 * k ≠ n + 2 ∧ Nonempty (Representation.Equiv R
            ((signedSubsetRepresentation (ι := Fin (n + 2)) k).comp H.subtype))) ∨
           ∃ (hk : 2 * k = n + 2) (s : ℂ), (s = 1 ∨ s = -1) ∧
             Nonempty (Representation.Equiv R
               (evenSignedSubsetEigenspace (ι := Fin (n + 2)) k
                 (by simpa only [Fintype.card_fin] using hk) s).toRepresentation)) := by
  obtain ⟨q, hq⟩ := exists_weylEquiv_typeD P b hn e he
  let emb : Fin 4 ↪ Fin (n + 2) := Fin.castLEEmb hn
  refine ⟨q, hq, ?_⟩
  simpa only [Fintype.card_fin] using
    (petiteWeylRepresentation_evenSigned_trivial_or_twoRow_or_subset hρ q emb (by
      obtain ⟨i, j, hi, hj, hmid, hab, hac, hbc⟩ := consecutive_triangle (n := n + 1) (by omega)
      let u := e.symm i.castSucc
      let v := e.symm j.castSucc
      have hu : e u = i.castSucc := e.apply_symm_apply _
      have hv : e v = j.castSucc := e.apply_symm_apply _
      have hne : i.castSucc ≠ j.castSucc := fun hx ↦ by
        have heq := congrArg Fin.val hx
        simp only [Fin.val_castSucc, hi, hj] at heq
        omega
      have huv : u ≠ v := fun hx ↦ hne (hu.symm.trans ((congrArg e hx).trans hv))
      refine ⟨i.succ, i.castSucc, j.succ, u, v, hab, hac, hbc, u.2, v.2,
        adjacent_of_cartan_ne_zero huv ?_, ?_, ?_⟩
      · rw [he, hu, hv]
        have hn' : ¬ n + 2 ≤ 2 := by omega
        have hn'' : 1 < n := by omega
        simp [CartanMatrix.D, Matrix.of_apply, hne, hi, hj, hn', hn'']
      · rw [swap_comm i.succ i.castSucc]
        have heq := hq u
        rw [hu, evenChain, Fin.lastCases_castSucc] at heq
        exact heq
      · have heq := hq v
        rw [hv, evenChain, Fin.lastCases_castSucc, ← hmid] at heq
        exact heq))

/-- Proposition 9.2 for type D, with the original petite hypothesis.

Blueprint: unitary_shimura.petite_classical_classification
-/
theorem petiteWeylRepresentation_typeD {n : ℕ} (hn : 4 ≤ n + 2)
    (h : TauCeti.HasCartanType P b (.D (n + 2))) (hρ : IsPetiteWeylRepresentation P b ρ) :
    ∃ q : evenSignedPermutation (ι := Fin (n + 2)) ≃* P.weylGroup,
      let H := evenSignedPermutation (ι := Fin (n + 2))
      let R := ρ.comp q.toMonoidHom
      Nonempty (Representation.Equiv R (Representation.trivial ℂ H ℂ)) ∨
        (∃ j, 2 * (j + 1) ≤ n + 2 ∧ Nonempty (Representation.Equiv R
          ((twoRowDeletionKernel (ι := Fin (n + 2)) j).toRepresentation.comp
            (SemidirectProduct.rightHom.comp H.subtype)))) ∨
        ∃ k, k ≤ n + 2 ∧
          ((2 * k ≠ n + 2 ∧ Nonempty (Representation.Equiv R
            ((signedSubsetRepresentation (ι := Fin (n + 2)) k).comp H.subtype))) ∨
           ∃ (hk : 2 * k = n + 2) (s : ℂ), (s = 1 ∨ s = -1) ∧
             Nonempty (Representation.Equiv R
               (evenSignedSubsetEigenspace (ι := Fin (n + 2)) k
                 (by simpa only [Fintype.card_fin] using hk) s).toRepresentation)) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨q, _, hq⟩ := petiteWeylRepresentation_typeD_with_simple_reflections hn e he hρ
  exact ⟨q, hq⟩

end Classification

end Langlands.RealCoveringGroups
