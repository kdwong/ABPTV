import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteWeylRepresentations

/-! # Weyl groups of a product of root systems -/

noncomputable section

open RootPairing

namespace Langlands.RealCoveringGroups

section

section Families

variable {ι ι₁ ι₂ X X₁ X₂ : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup X₁] [Module ℝ X₁]
  [AddCommGroup X₂] [Module ℝ X₂]

set_option backward.isDefEq.respectTransparency false in
private theorem productBaseFamily
    (e : ι₁ ⊕ ι₂ ≃ ι) (d : X ≃ₗ[ℝ] X₁ × X₂)
    (v : ι → X) (v₁ : ι₁ → X₁) (v₂ : ι₂ → X₂)
    (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (h₁ : ∀ i, d (v (e (.inl i))) = (v₁ i, 0))
    (h₂ : ∀ i, d (v (e (.inr i))) = (0, v₂ i))
    (hI₁ : LinearIndepOn ℝ v₁ s₁) (hI₂ : LinearIndepOn ℝ v₂ s₂)
    (hP₁ : ∀ i, v₁ i ∈ AddSubmonoid.closure (v₁ '' (s₁ : Set ι₁)) ∨
      -v₁ i ∈ AddSubmonoid.closure (v₁ '' (s₁ : Set ι₁)))
    (hP₂ : ∀ i, v₂ i ∈ AddSubmonoid.closure (v₂ '' (s₂ : Set ι₂)) ∨
      -v₂ i ∈ AddSubmonoid.closure (v₂ '' (s₂ : Set ι₂))) :
    let s := (s₁.disjSum s₂).map e.toEmbedding
    LinearIndepOn ℝ v s ∧ ∀ i, v i ∈ AddSubmonoid.closure (v '' (s : Set ι)) ∨
      -v i ∈ AddSubmonoid.closure (v '' (s : Set ι)) := by
  classical
  intro s
  have hmem₁ (i : ι₁) : e (.inl i) ∈ s ↔ i ∈ s₁ := by simp [s]
  have hmem₂ (i : ι₂) : e (.inr i) ∈ s ↔ i ∈ s₂ := by simp [s]
  let j : ↥s₁ ⊕ ↥s₂ → ↥s := Sum.elim
    (fun i ↦ ⟨e (.inl i.val), (hmem₁ _).mpr i.property⟩)
    (fun i ↦ ⟨e (.inr i.val), (hmem₂ _).mpr i.property⟩)
  have hj : Function.Bijective j := by
    constructor
    · rintro (i | i) (k | k) h
      · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (e.injective (congrArg Subtype.val h))))
      · exact (Sum.inl_ne_inr (e.injective (congrArg Subtype.val h))).elim
      · exact (Sum.inr_ne_inl (e.injective (congrArg Subtype.val h))).elim
      · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj (e.injective (congrArg Subtype.val h))))
    · rintro ⟨i, hi⟩
      obtain ⟨k, rfl⟩ := e.surjective i
      rcases k with k | k
      · exact ⟨.inl ⟨k, (hmem₁ k).mp hi⟩, rfl⟩
      · exact ⟨.inr ⟨k, (hmem₂ k).mp hi⟩, rfl⟩
  let J := Equiv.ofBijective j hj
  let l₁ := d.symm.toLinearMap.comp (LinearMap.inl ℝ X₁ X₂)
  let l₂ := d.symm.toLinearMap.comp (LinearMap.inr ℝ X₁ X₂)
  have hl₁ (i : ι₁) : l₁ (v₁ i) = v (e (.inl i)) := by
    apply d.injective
    exact (d.apply_symm_apply (v₁ i, 0)).trans (h₁ i).symm
  have hl₂ (i : ι₂) : l₂ (v₂ i) = v (e (.inr i)) := by
    apply d.injective
    exact (d.apply_symm_apply (0, v₂ i)).trans (h₂ i).symm
  constructor
  · change LinearIndependent ℝ (fun i : ↥s ↦ v i.val)
    apply (linearIndependent_equiv J).mp
    apply LinearIndependent.of_comp d.toLinearMap
    have he : d.toLinearMap ∘ ((fun i : ↥s ↦ v i.val) ∘ J) =
        Sum.elim (LinearMap.inl ℝ X₁ X₂ ∘ fun i : ↥s₁ ↦ v₁ i.val)
          (LinearMap.inr ℝ X₁ X₂ ∘ fun i : ↥s₂ ↦ v₂ i.val) := by
      funext i
      rcases i with i | i
      · exact h₁ i.val
      · exact h₂ i.val
    rw [he]
    exact linearIndependent_inl_union_inr' hI₁ hI₂
  · let U := AddSubmonoid.closure (v '' (s : Set ι))
    have hm₁ : AddSubmonoid.closure (v₁ '' (s₁ : Set ι₁)) ≤ U.comap l₁.toAddMonoidHom := by
      apply AddSubmonoid.closure_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      change l₁ (v₁ i) ∈ U
      rw [hl₁]
      exact AddSubmonoid.subset_closure ⟨e (.inl i), (hmem₁ i).mpr hi, rfl⟩
    have hm₂ : AddSubmonoid.closure (v₂ '' (s₂ : Set ι₂)) ≤ U.comap l₂.toAddMonoidHom := by
      apply AddSubmonoid.closure_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      change l₂ (v₂ i) ∈ U
      rw [hl₂]
      exact AddSubmonoid.subset_closure ⟨e (.inr i), (hmem₂ i).mpr hi, rfl⟩
    intro i
    obtain ⟨k, rfl⟩ := e.surjective i
    rcases k with k | k
    · rcases hP₁ k with h | h
      · exact Or.inl (by
          change v (e (.inl k)) ∈ U
          rw [← hl₁]
          exact hm₁ h)
      · exact Or.inr (by
          change -v (e (.inl k)) ∈ U
          rw [← hl₁, ← map_neg]
          exact hm₁ h)
    · rcases hP₂ k with h | h
      · exact Or.inl (by
          change v (e (.inr k)) ∈ U
          rw [← hl₂]
          exact hm₂ h)
      · exact Or.inr (by
          change -v (e (.inr k)) ∈ U
          rw [← hl₂, ← map_neg]
          exact hm₂ h)

end Families

variable {ι ι₁ ι₂ X Y X₁ Y₁ X₂ Y₂ : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup X₁] [Module ℝ X₁] [AddCommGroup Y₁] [Module ℝ Y₁]
  [AddCommGroup X₂] [Module ℝ X₂] [AddCommGroup Y₂] [Module ℝ Y₂]
  (P : RootPairing ι ℝ X Y) (P₁ : RootPairing ι₁ ℝ X₁ Y₁) (P₂ : RootPairing ι₂ ℝ X₂ Y₂)

set_option backward.isDefEq.respectTransparency false in
/-- The union of the two simple supports is a base for the root
system with both roots and coroots in the respective summands.

Blueprint: unitary_shimura.product_cartan_roots
-/
theorem exists_product_rootSystem_base (b₁ : P₁.Base) (b₂ : P₂.Base)
    (e : ι₁ ⊕ ι₂ ≃ ι) (d : X ≃ₗ[ℝ] X₁ × X₂) (c : Y ≃ₗ[ℝ] Y₁ × Y₂)
    (hr₁ : ∀ i, d (P.root (e (.inl i))) = (P₁.root i, 0))
    (hr₂ : ∀ j, d (P.root (e (.inr j))) = (0, P₂.root j))
    (hc₁ : ∀ i, c (P.coroot (e (.inl i))) = (P₁.coroot i, 0))
    (hc₂ : ∀ j, c (P.coroot (e (.inr j))) = (0, P₂.coroot j)) :
    ∃ b : P.Base, (∀ i, e (.inl i) ∈ b.support ↔ i ∈ b₁.support) ∧
      (∀ j, e (.inr j) ∈ b.support ↔ j ∈ b₂.support) := by
  obtain ⟨hI, hP⟩ := productBaseFamily e d P.root P₁.root P₂.root b₁.support b₂.support
    hr₁ hr₂ b₁.linearIndepOn_root b₂.linearIndepOn_root b₁.root_mem_or_neg_mem b₂.root_mem_or_neg_mem
  obtain ⟨hIc, hPc⟩ := productBaseFamily e c P.coroot P₁.coroot P₂.coroot b₁.support b₂.support
    hc₁ hc₂ b₁.linearIndepOn_coroot b₂.linearIndepOn_coroot b₁.coroot_mem_or_neg_mem b₂.coroot_mem_or_neg_mem
  let b : P.Base := ⟨(b₁.support.disjSum b₂.support).map e.toEmbedding, hI, hIc, hP, hPc⟩
  exact ⟨b, fun i ↦ by simp [b], fun j ↦ by simp [b]⟩

end

variable {ι ι₁ ι₂ X Y X₁ Y₁ X₂ Y₂ : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup X₁] [Module ℝ X₁] [AddCommGroup Y₁] [Module ℝ Y₁]
  [AddCommGroup X₂] [Module ℝ X₂] [AddCommGroup Y₂] [Module ℝ Y₂]
  (P : RootPairing ι ℝ X Y) (P₁ : RootPairing ι₁ ℝ X₁ Y₁) (P₂ : RootPairing ι₂ ℝ X₂ Y₂)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3800000 in
/-- The two block families of reflections identify the product Weyl
group with the product of the factor Weyl groups.

Blueprint: unitary_shimura.product_cartan_roots
-/
theorem exists_product_rootSystem_weylEquiv
    (e : ι₁ ⊕ ι₂ ≃ ι) (d : X ≃ₗ[ℝ] X₁ × X₂) (c : Y ≃ₗ[ℝ] Y₁ × Y₂)
    (hr₁ : ∀ i, d (P.root (e (.inl i))) = (P₁.root i, 0))
    (hr₂ : ∀ j, d (P.root (e (.inr j))) = (0, P₂.root j))
    (hc₁ : ∀ i, c (P.coroot (e (.inl i))) = (P₁.coroot i, 0))
    (hc₂ : ∀ j, c (P.coroot (e (.inr j))) = (0, P₂.coroot j))
    (hv : ∀ x y, P.toLinearMap x y =
      P₁.toLinearMap (d x).1 (c y).1 + P₂.toLinearMap (d x).2 (c y).2) :
    ∃ w : P.weylGroup ≃* P₁.weylGroup × P₂.weylGroup,
      (∀ i, w (weylGroup.ofIdx P (e (.inl i))) = (weylGroup.ofIdx P₁ i, 1)) ∧
      (∀ j, w (weylGroup.ofIdx P (e (.inr j))) = (1, weylGroup.ofIdx P₂ j)) := by
  let a := (RootPairing.Equiv.weightHom P).domRestrict P.weylGroup
  let a₁ := (RootPairing.Equiv.weightHom P₁).domRestrict P₁.weylGroup
  let a₂ := (RootPairing.Equiv.weightHom P₂).domRestrict P₂.weylGroup
  have ha : Function.Injective a :=
    (RootPairing.Equiv.weightHom_injective P).comp Subtype.val_injective
  have ha₁ : Function.Injective a₁ :=
    (RootPairing.Equiv.weightHom_injective P₁).comp Subtype.val_injective
  have ha₂ : Function.Injective a₂ :=
    (RootPairing.Equiv.weightHom_injective P₂).comp Subtype.val_injective
  let F : (P₁.weylGroup × P₂.weylGroup) →* (X ≃ₗ[ℝ] X) :=
    { toFun := fun u ↦ (d.trans ((a₁ u.1).prodCongr (a₂ u.2))).trans d.symm
      map_one' := by
        ext x
        change d.symm ((a₁ 1) (d x).1, (a₂ 1) (d x).2) = x
        rw [map_one, map_one]
        exact d.symm_apply_apply x
      map_mul' := by
        intro u v
        ext x
        change d.symm ((a₁ (u.1 * v.1)) (d x).1, (a₂ (u.2 * v.2)) (d x).2) =
          d.symm ((a₁ u.1) (d (d.symm ((a₁ v.1) (d x).1, (a₂ v.2) (d x).2))).1,
            (a₂ u.2) (d (d.symm ((a₁ v.1) (d x).1, (a₂ v.2) (d x).2))).2)
        rw [d.apply_symm_apply, map_mul, map_mul] <;> rfl }
  have hF (u : P₁.weylGroup × P₂.weylGroup) (x : X) :
      d (F u x) = ((a₁ u.1) (d x).1, (a₂ u.2) (d x).2) := d.apply_symm_apply _
  have hFi : Function.Injective F := by
    intro u v huv
    apply Prod.ext
    · apply ha₁
      apply LinearEquiv.ext
      intro x
      have he := congrArg (fun f : X ≃ₗ[ℝ] X ↦ (d (f (d.symm (x, 0)))).1) huv
      change (d (F u (d.symm (x, 0)))).1 = (d (F v (d.symm (x, 0)))).1 at he
      simpa only [hF, d.apply_symm_apply] using he
    · apply ha₂
      apply LinearEquiv.ext
      intro y
      have he := congrArg (fun f : X ≃ₗ[ℝ] X ↦ (d (f (d.symm (0, y)))).2) huv
      change (d (F u (d.symm (0, y)))).2 = (d (F v (d.symm (0, y)))).2 at he
      simpa only [hF, d.apply_symm_apply] using he
  have h₁ (i : ι₁) : F (weylGroup.ofIdx P₁ i, 1) = P.reflection (e (.inl i)) := by
    apply LinearEquiv.ext
    intro x
    apply d.injective
    have h : P.coroot' (e (.inl i)) x = P₁.coroot' i (d x).1 := by
      change P.toLinearMap x (P.coroot (e (.inl i))) =
        P₁.toLinearMap (d x).1 (P₁.coroot i)
      rw [hv, hc₁]
      simp
    rw [hF, P.reflection_apply, map_sub, map_smul, hr₁, h]
    have hi : a₁ (weylGroup.ofIdx P₁ i) = P₁.reflection i :=
      RootPairing.Equiv.reflection_weightEquiv P₁ i
    rw [hi, P₁.reflection_apply, map_one]
    exact Prod.ext rfl (by simp)
  have h₂ (j : ι₂) : F (1, weylGroup.ofIdx P₂ j) = P.reflection (e (.inr j)) := by
    apply LinearEquiv.ext
    intro x
    apply d.injective
    have h : P.coroot' (e (.inr j)) x = P₂.coroot' j (d x).2 := by
      change P.toLinearMap x (P.coroot (e (.inr j))) =
        P₂.toLinearMap (d x).2 (P₂.coroot j)
      rw [hv, hc₂]
      simp
    rw [hF, P.reflection_apply, map_sub, map_smul, hr₂, h]
    have hj : a₂ (weylGroup.ofIdx P₂ j) = P₂.reflection j :=
      RootPairing.Equiv.reflection_weightEquiv P₂ j
    rw [hj, P₂.reflection_apply, map_one]
    exact Prod.ext (by simp) rfl
  have haR (i : ι) : a (weylGroup.ofIdx P i) = P.reflection i :=
    RootPairing.Equiv.reflection_weightEquiv P i
  let L := a.range.comap (F.comp (MonoidHom.inl P₁.weylGroup P₂.weylGroup))
  have hL : P₁.weylGroup ≤ L.map P₁.weylGroup.subtype := by
    change Subgroup.closure (Set.range (RootPairing.Equiv.reflection P₁)) ≤ _
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨weylGroup.ofIdx P₁ i, ?_, rfl⟩
    change F (weylGroup.ofIdx P₁ i, 1) ∈ a.range
    exact ⟨weylGroup.ofIdx P (e (.inl i)), (haR _).trans (h₁ i).symm⟩
  have hl (u : P₁.weylGroup) : F (u, 1) ∈ a.range := by
    obtain ⟨v, hv, hvu⟩ := hL u.property
    have h : v = u := Subtype.ext hvu
    exact h ▸ hv
  let R := a.range.comap (F.comp (MonoidHom.inr P₁.weylGroup P₂.weylGroup))
  have hR : P₂.weylGroup ≤ R.map P₂.weylGroup.subtype := by
    change Subgroup.closure (Set.range (RootPairing.Equiv.reflection P₂)) ≤ _
    rw [Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨weylGroup.ofIdx P₂ j, ?_, rfl⟩
    change F (1, weylGroup.ofIdx P₂ j) ∈ a.range
    exact ⟨weylGroup.ofIdx P (e (.inr j)), (haR _).trans (h₂ j).symm⟩
  have hr (u : P₂.weylGroup) : F (1, u) ∈ a.range := by
    obtain ⟨v, hv, hvu⟩ := hR u.property
    have h : v = u := Subtype.ext hvu
    exact h ▸ hv
  have hRange : a.range = F.range := by
    apply le_antisymm
    · change ((RootPairing.Equiv.weightHom P).domRestrict P.weylGroup).range ≤ F.range
      rw [range_weylGroup_weightHom, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      obtain ⟨k, rfl⟩ := e.surjective i
      rcases k with i | j
      · exact ⟨(weylGroup.ofIdx P₁ i, 1), h₁ i⟩
      · exact ⟨(1, weylGroup.ofIdx P₂ j), h₂ j⟩
    · rintro _ ⟨⟨u, v⟩, rfl⟩
      have tm := a.range.mul_mem (hl u) (hr v)
      rw [← map_mul] at tm
      simpa only [Prod.mk_mul_mk, mul_one, one_mul] using tm
  let aEquiv : P.weylGroup ≃* a.range := MonoidHom.ofInjective (f := a) ha
  let fEquiv : (P₁.weylGroup × P₂.weylGroup) ≃* F.range := MonoidHom.ofInjective (f := F) hFi
  let rangeEquiv : a.range ≃* F.range := MulEquiv.subgroupCongr hRange
  let w : P.weylGroup ≃* P₁.weylGroup × P₂.weylGroup :=
    aEquiv.trans (rangeEquiv.trans fEquiv.symm)
  have hw (x : P.weylGroup) : F (w x) = a x := by
    change F (fEquiv.symm (rangeEquiv (aEquiv x))) = a x
    have h := MonoidHom.apply_ofInjective_symm (f := F) hFi (rangeEquiv (aEquiv x))
    exact h.trans (show (rangeEquiv (aEquiv x)).val = a x from rfl)
  refine ⟨w, ?_, ?_⟩
  · intro i
    apply hFi
    calc
      F (w (weylGroup.ofIdx P (e (.inl i)))) = a (weylGroup.ofIdx P (e (.inl i))) := hw _
      _ = P.reflection (e (.inl i)) := haR _
      _ = F (weylGroup.ofIdx P₁ i, 1) := (h₁ i).symm
  · intro j
    apply hFi
    calc
      F (w (weylGroup.ofIdx P (e (.inr j)))) = a (weylGroup.ofIdx P (e (.inr j))) := hw _
      _ = P.reflection (e (.inr j)) := haR _
      _ = F (1, weylGroup.ofIdx P₂ j) := (h₂ j).symm

set_option backward.isDefEq.respectTransparency false in
/-- The product preserves adjacency within each factor, has no
adjacency across factors, and has no embedded G₂ if the factors
have none.

Blueprint: unitary_shimura.product_cartan_roots
-/
theorem product_rootSystem_adjacency_and_no_embeddedG2
    [P.IsCrystallographic] [P.IsReduced]
    [P₁.IsCrystallographic] [P₁.IsReduced] [P₂.IsCrystallographic] [P₂.IsReduced]
    [IsEmpty P₁.EmbeddedG2] [IsEmpty P₂.EmbeddedG2]
    (e : ι₁ ⊕ ι₂ ≃ ι) (d : X ≃ₗ[ℝ] X₁ × X₂) (c : Y ≃ₗ[ℝ] Y₁ × Y₂)
    (hr₁ : ∀ i, d (P.root (e (.inl i))) = (P₁.root i, 0))
    (hr₂ : ∀ j, d (P.root (e (.inr j))) = (0, P₂.root j))
    (hc₁ : ∀ i, c (P.coroot (e (.inl i))) = (P₁.coroot i, 0))
    (hc₂ : ∀ j, c (P.coroot (e (.inr j))) = (0, P₂.coroot j))
    (hv : ∀ x y, P.toLinearMap x y =
      P₁.toLinearMap (d x).1 (c y).1 + P₂.toLinearMap (d x).2 (c y).2) :
    (∀ i j, AreAdjacentRoots P (e (.inl i)) (e (.inl j)) ↔ AreAdjacentRoots P₁ i j) ∧
    (∀ i j, AreAdjacentRoots P (e (.inr i)) (e (.inr j)) ↔ AreAdjacentRoots P₂ i j) ∧
    (∀ i j, ¬ AreAdjacentRoots P (e (.inl i)) (e (.inr j))) ∧
    (∀ i j, ¬ AreAdjacentRoots P (e (.inr j)) (e (.inl i))) ∧
    IsEmpty P.EmbeddedG2 := by
  have h₁ (i j : ι₁) : P.pairing (e (.inl i)) (e (.inl j)) = P₁.pairing i j := by
    rw [← P.root_coroot_eq_pairing, hv, hr₁, hc₁]
    simp
  have h₂ (i j : ι₂) : P.pairing (e (.inr i)) (e (.inr j)) = P₂.pairing i j := by
    rw [← P.root_coroot_eq_pairing, hv, hr₂, hc₂]
    simp
  have h₁₂ (i : ι₁) (j : ι₂) : P.pairing (e (.inl i)) (e (.inr j)) = 0 := by
    rw [← P.root_coroot_eq_pairing, hv, hr₁, hc₂]
    simp
  have h₂₁ (i : ι₁) (j : ι₂) : P.pairing (e (.inr j)) (e (.inl i)) = 0 := by
    rw [← P.root_coroot_eq_pairing, hv, hr₂, hc₁]
    simp
  let l₁ := d.symm.toLinearMap.comp (LinearMap.inl ℝ X₁ X₂)
  let l₂ := d.symm.toLinearMap.comp (LinearMap.inr ℝ X₁ X₂)
  have hl₁ (i : ι₁) : l₁ (P₁.root i) = P.root (e (.inl i)) := by
    apply d.injective
    exact (d.apply_symm_apply _).trans (hr₁ i).symm
  have hl₂ (j : ι₂) : l₂ (P₂.root j) = P.root (e (.inr j)) := by
    apply d.injective
    exact (d.apply_symm_apply _).trans (hr₂ j).symm
  have hi₁ : Function.Injective l₁ := d.symm.injective.comp LinearMap.inl_injective
  have hi₂ : Function.Injective l₂ := d.symm.injective.comp LinearMap.inr_injective
  have hadj₁ (i j : ι₁) :
      AreAdjacentRoots P (e (.inl i)) (e (.inl j)) ↔ AreAdjacentRoots P₁ i j := by
    have h : ![P.root (e (.inl i)), P.root (e (.inl j))] = l₁ ∘ ![P₁.root i, P₁.root j] := by
      funext k
      fin_cases k
      · exact (hl₁ i).symm
      · exact (hl₁ j).symm
    simp only [AreAdjacentRoots, h₁, h]
    exact and_congr_left' ⟨LinearIndependent.of_comp l₁,
      fun h ↦ h.map' l₁ (LinearMap.ker_eq_bot.mpr hi₁)⟩
  have hadj₂ (i j : ι₂) :
      AreAdjacentRoots P (e (.inr i)) (e (.inr j)) ↔ AreAdjacentRoots P₂ i j := by
    have h : ![P.root (e (.inr i)), P.root (e (.inr j))] = l₂ ∘ ![P₂.root i, P₂.root j] := by
      funext k
      fin_cases k
      · exact (hl₂ i).symm
      · exact (hl₂ j).symm
    simp only [AreAdjacentRoots, h₂, h]
    exact and_congr_left' ⟨LinearIndependent.of_comp l₂,
      fun h ↦ h.map' l₂ (LinearMap.ker_eq_bot.mpr hi₂)⟩
  refine ⟨hadj₁, hadj₂, fun i j h ↦ h.2 (h₁₂ i j), fun i j h ↦ h.2 (h₂₁ i j), ⟨?_⟩⟩
  intro T
  letI : P.EmbeddedG2 := T
  have hT := EmbeddedG2.pairing_long_short P
  obtain ⟨i, hi⟩ := e.surjective (EmbeddedG2.long P)
  obtain ⟨j, hj⟩ := e.surjective (EmbeddedG2.short P)
  rw [← hi, ← hj] at hT
  rcases i with i | i <;> rcases j with j | j
  · have hc : P₁.pairingIn ℤ i j = -3 := by
      apply (FaithfulSMul.algebraMap_injective ℤ ℝ)
      rw [P₁.algebraMap_pairingIn ℤ, ← h₁ i j, hT]
      norm_num
    exact isEmptyElim (show P₁.EmbeddedG2 from
      { long := i, short := j, pairingIn_long_short := hc })
  · rw [h₁₂] at hT
    norm_num at hT
  · rw [h₂₁] at hT
    norm_num at hT
  · have hc : P₂.pairingIn ℤ i j = -3 := by
      apply (FaithfulSMul.algebraMap_injective ℤ ℝ)
      rw [P₂.algebraMap_pairingIn ℤ, ← h₂ i j, hT]
      norm_num
    exact isEmptyElim (show P₂.EmbeddedG2 from
      { long := i, short := j, pairingIn_long_short := hc })

end Langlands.RealCoveringGroups
