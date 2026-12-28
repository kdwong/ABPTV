import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.CompactRootBasis
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootSubspaceCompactAdjoint

/-! # A self-centralizing span of strongly orthogonal compact root generators -/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

section

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [IsKilling ℝ L] (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]

local notation "P" => IsKilling.rootSystem a

/-- The span of the compact generators corresponding to roots in the given
additive subgroup of the dual of the split Cartan.

Blueprint: unitary_shimura.self_centralizing_compact_root_span
-/
def compactRootSpanInAddSubgroup
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L) (U : AddSubgroup (Module.Dual ℝ a)) :
    Submodule ℝ L :=
  Submodule.span ℝ ((fun β ↦ normalizedRootGenerator (φ β)) '' {β | (P).root β ∈ U})

/-- The span of the compact generators corresponding to roots in the given
subspace of the dual of the split Cartan.

Blueprint: unitary_shimura.self_centralizing_compact_root_span
-/
def compactRootSpanIn
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L) (U : Submodule ℝ (Module.Dual ℝ a)) :
    Submodule ℝ L :=
  compactRootSpanInAddSubgroup a φ U.toAddSubgroup

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- If a linear map acts by the sign of membership in the additive subgroup
on each compact root generator, its fixed space in the full compact root span
is the span of the generators with positive sign.

Blueprint: unitary_shimura.self_centralizing_compact_root_span
-/
theorem compactRootSpanInAddSubgroup_eq_inf_fixed
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (U : AddSubgroup (Module.Dual ℝ a)) (d : L →ₗ[ℝ] L)
    (hd : ∀ j : a.root, d (normalizedRootGenerator (φ j)) =
      if (P).root j ∈ U then normalizedRootGenerator (φ j) else -normalizedRootGenerator (φ j)) :
    Submodule.span ℝ (Set.range fun j ↦ normalizedRootGenerator (φ j)) ⊓
      (d - LinearMap.id).ker = compactRootSpanInAddSubgroup a φ U := by
  classical
  let z (j : a.root) := normalizedRootGenerator (φ j)
  let W := compactRootSpanInAddSubgroup a φ U
  let p : L →ₗ[ℝ] L := (1 / 2 : ℝ) • (LinearMap.id + d)
  have hp (x : L) (hx : d x = x) : p x = x := by
    change (1 / 2 : ℝ) • (x + d x) = x
    rw [hx, ← two_smul ℝ x, smul_smul]
    norm_num
  have hmap : Submodule.span ℝ (Set.range z) ≤ W.comap p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change p (z j) ∈ W
    by_cases h : (P).root j ∈ U
    · rw [hp _ ((hd j).trans (if_pos h))]
      exact Submodule.subset_span ⟨j, h, rfl⟩
    · have hz : p (z j) = 0 := by
        change (1 / 2 : ℝ) • (z j + d (z j)) = 0
        rw [show d (z j) = -z j from (hd j).trans (if_neg h), add_neg_cancel, smul_zero]
      rw [hz]
      exact W.zero_mem
  apply le_antisymm
  · intro x hx
    have hfix : d x = x := sub_eq_zero.mp hx.2
    have hm : p x ∈ W := hmap hx.1
    rwa [hp x hfix] at hm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨Submodule.subset_span ⟨j, rfl⟩, sub_eq_zero.mpr ((hd j).trans (if_pos hj))⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- For compact generators attached to roots in an additive subgroup, the centralizer of a root of
maximal root length is its line plus the span of the orthogonal root
generators.

Blueprint: unitary_shimura.self_centralizing_compact_root_span
-/
theorem compactRootSpanInAddSubgroup_inf_ad_ker_of_maximal
    (B : (P).RootPositiveForm ℤ) (U : AddSubgroup (Module.Dual ℝ a)) (α : a.root)
    (hmax : ∀ j, (P).root j ∈ U → B.rootLength j ≤ B.rootLength α) (hα : (P).root α ∈ U)
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ h : a, ϑ (h : L) = -(h : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = ϑ (φ j X)) :
    let Z := normalizedRootGenerator (φ α)
    let W := U ⊓ (Module.Dual.eval ℝ a (IsKilling.coroot α.1)).ker.toAddSubgroup
    compactRootSpanInAddSubgroup a φ U ⊓ (LieAlgebra.ad ℝ L Z).ker =
      (ℝ ∙ Z) ⊔ compactRootSpanInAddSubgroup a φ W := by
  let h := IsKilling.coroot α.1
  let W := U ⊓ (Module.Dual.eval ℝ a h).ker.toAddSubgroup
  let z (j : a.root) := normalizedRootGenerator (φ j)
  let Z := z α
  let T := LieAlgebra.ad ℝ L Z
  let F : L →ₗ[ℝ] L := LinearMap.id + T.comp T
  let S := compactRootSpanInAddSubgroup a φ
  have hF (Y : L) : F Y = Y + T (T Y) := rfl
  have hz : T Z = 0 := lie_self _
  have hzero (Y : L) (hy : T Y = 0) : F Y = Y := by rw [hF, hy, map_zero, add_zero]
  have hOrth (j : a.root) (hj : (P).root j ∈ U) (h0 : (P).root j h = 0) : T (z j) = 0 :=
    (normalizedRootGenerator_lie_eq_zero_of_stronglyOrthogonal a ϑ ha α j
      (isStronglyOrthogonal_of_rootLength_max_in_addSubgroup a B U α j hmax hα hj h0)
      (φ α) (φ j) (hφ j) (he α) (he j) (hτ α) (hτ j)).1
  have hmap : S U ≤ ((ℝ ∙ Z) ⊔ S W).comap F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change (P).root j ∈ U at hj
    change F (z j) ∈ (ℝ ∙ Z) ⊔ S W
    by_cases hp : (P).root j = (P).root α
    · have hja := (P).root.injective hp
      subst j
      change F Z ∈ (ℝ ∙ Z) ⊔ S W
      rw [hzero Z hz]
      exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self Z)
    by_cases hn : (P).root j = -(P).root α
    · rw [(P).root_eq_neg_iff.mp hn]
      rcases normalizedRootGenerator_opposite_eq_or_eq_neg a ϑ ha α φ hφ he hτ with heq | heq
      · change z ((P).reflectionPerm α α) = Z at heq
        rw [heq, hzero Z hz]
        exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self Z)
      · change z ((P).reflectionPerm α α) = -Z at heq
        rw [heq, map_neg, hzero Z hz]
        exact Submodule.mem_sup_left (Submodule.neg_mem _ (Submodule.mem_span_singleton_self Z))
    by_cases h0 : (P).root j h = 0
    · rw [hzero _ (hOrth j hj h0)]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, ⟨hj, h0⟩, rfl⟩)
    · have hsq : T (T (z j)) = -z j :=
        compact_root_adjoint_sq_of_maximal_in_addSubgroup a B U α j hmax hα hj hp hn h0
          ϑ ha φ hφ he hτ
      rw [hF, hsq, add_neg_cancel]
      exact Submodule.zero_mem _
  change S U ⊓ T.ker = (ℝ ∙ Z) ⊔ S W
  apply le_antisymm
  · intro X hX
    have hs : F X ∈ (ℝ ∙ Z) ⊔ S W := hmap hX.1
    rwa [hzero X hX.2] at hs
  · apply sup_le
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      exact ⟨Submodule.subset_span ⟨α, hα, rfl⟩, hz⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      change (P).root j ∈ U ∧ (P).root j h = 0 at hj
      exact ⟨Submodule.subset_span ⟨j, hj.1, rfl⟩, hOrth j hj.1 hj.2⟩

end

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [IsKilling ℝ L] (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]

local notation "P" => IsKilling.rootSystem a

private theorem strongOrthogonal_reverse {α β : a.root}
    (h : (P).IsStronglyOrthogonal α β) : (P).IsStronglyOrthogonal β α := by
  obtain ⟨hne, hn, hsum, hsub⟩ := h
  refine ⟨hne.symm, ?_, ?_, ?_⟩
  · intro he
    apply hn
    rw [he, neg_neg]
  · rwa [add_comm]
  · rw [show (P).root β - (P).root α = -((P).root α - (P).root β) by abel,
      (P).neg_mem_range_root_iff]
    exact hsub

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
private theorem insert_maximal_root_selfCentralizing [DecidableEq a.root]
    (B : (P).RootPositiveForm ℤ) (V : AddSubgroup (Module.Dual ℝ a))
    (α : a.root) (hα : (P).root α ∈ V)
    (hmax : ∀ j, (P).root j ∈ V → B.rootLength j ≤ B.rootLength α)
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ h : a, ϑ (h : L) = -(h : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = ϑ (φ j X))
    (S : Finset a.root) (hp : (↑S : Set a.root).Pairwise (P).IsStronglyOrthogonal)
    (hS : ∀ j ∈ S, (P).root j ∈
      V ⊓ (Module.Dual.eval ℝ a (IsKilling.coroot α.1)).ker.toAddSubgroup)
    (htail : ∀ X ∈ compactRootSpanInAddSubgroup a φ
      (V ⊓ (Module.Dual.eval ℝ a (IsKilling.coroot α.1)).ker.toAddSubgroup),
      (∀ j ∈ S, ⁅normalizedRootGenerator (φ j), X⁆ = 0) →
        X ∈ Submodule.span ℝ ((fun j ↦ normalizedRootGenerator (φ j)) '' (↑S : Set a.root))) :
    let z (j : a.root) := normalizedRootGenerator (φ j)
    (∀ j ∈ insert α S, (P).root j ∈ V) ∧
      (↑(insert α S) : Set a.root).Pairwise (P).IsStronglyOrthogonal ∧
      ∀ X ∈ compactRootSpanInAddSubgroup a φ V, (∀ j ∈ insert α S, ⁅z j, X⁆ = 0) →
        X ∈ Submodule.span ℝ (z '' (↑(insert α S) : Set a.root)) := by
  classical
  let z (j : a.root) := normalizedRootGenerator (φ j)
  let h := IsKilling.coroot α.1
  let W := V ⊓ (Module.Dual.eval ℝ a h).ker.toAddSubgroup
  have hWV : W ≤ V := inf_le_left
  have hstrong (j : a.root) (hj : j ∈ S) : (P).IsStronglyOrthogonal α j := by
    have hm := hS j hj
    change (P).root j ∈ V ∧ (P).root j h = 0 at hm
    exact isStronglyOrthogonal_of_rootLength_max_in_addSubgroup a B V α j hmax hα hm.1 hm.2
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hα
    · exact hWV (hS j hj)
  · rw [Finset.coe_insert, Set.pairwise_insert]
    exact ⟨hp, fun j hj _ ↦ ⟨hstrong j hj, strongOrthogonal_reverse a (hstrong j hj)⟩⟩
  · intro X hX hComm
    have hXα : ⁅z α, X⁆ = 0 := hComm α (Finset.mem_insert_self α S)
    have hdecomp := compactRootSpanInAddSubgroup_inf_ad_ker_of_maximal
      a B V α hmax hα ϑ ha φ hφ he hτ
    have hsX : X ∈ (ℝ ∙ z α) ⊔ compactRootSpanInAddSubgroup a φ W := by
      change compactRootSpanInAddSubgroup a φ V ⊓ (LieAlgebra.ad ℝ L (z α)).ker =
        (ℝ ∙ z α) ⊔ compactRootSpanInAddSubgroup a φ W at hdecomp
      rw [← hdecomp]
      exact ⟨hX, hXα⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hsX
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
    have hyComm (j : a.root) (hj : j ∈ S) : ⁅z j, y⁆ = 0 := by
      have hja : ⁅z j, z α⁆ = 0 :=
        (normalizedRootGenerator_lie_eq_zero_of_stronglyOrthogonal a ϑ ha j α
          (strongOrthogonal_reverse a (hstrong j hj)) (φ j) (φ α) (hφ α)
          (he j) (he α) (hτ j) (hτ α)).1
      have hh := hComm j (Finset.mem_insert_of_mem hj)
      rw [← hxy, lie_add, ← hc, lie_smul, hja, smul_zero, zero_add] at hh
      exact hh
    have hyspan := htail y hy hyComm
    let T := Submodule.span ℝ (z '' (↑(insert α S) : Set a.root))
    have hline : (ℝ ∙ z α) ≤ T := (Submodule.span_singleton_le_iff_mem _ _).mpr
      (Submodule.subset_span ⟨α, Finset.mem_insert_self α S, rfl⟩)
    have htaille : Submodule.span ℝ (z '' (↑S : Set a.root)) ≤ T :=
      Submodule.span_mono (Set.image_mono fun j hj ↦ Finset.mem_insert_of_mem hj)
    change X ∈ T
    rw [← hxy]
    exact T.add_mem (hline hx) (htaille hyspan)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- For roots in an additive subgroup of the dual Cartan, a family of
pairwise strongly orthogonal roots has compact generators spanning their
common centralizer within the span of the given compact generators.

Blueprint: unitary_shimura.self_centralizing_compact_root_span
-/
theorem exists_stronglyOrthogonal_centralizer_in_compactRootSpanInAddSubgroup
    (B : (P).RootPositiveForm ℤ) (U : AddSubgroup (Module.Dual ℝ a))
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ h : a, ϑ (h : L) = -(h : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = ϑ (φ j X)) :
    let z (j : a.root) := normalizedRootGenerator (φ j)
    ∃ S : Finset a.root, (∀ j ∈ S, (P).root j ∈ U) ∧
      (↑S : Set a.root).Pairwise (P).IsStronglyOrthogonal ∧
      ∀ X ∈ compactRootSpanInAddSubgroup a φ U, (∀ j ∈ S, ⁅z j, X⁆ = 0) →
        X ∈ Submodule.span ℝ (z '' (↑S : Set a.root)) := by
  classical
  let z (j : a.root) := normalizedRootGenerator (φ j)
  let A (V : AddSubgroup (Module.Dual ℝ a)) : Finset a.root :=
    Finset.univ.filter fun j ↦ (P).root j ∈ V
  have hA (V : AddSubgroup (Module.Dual ℝ a)) (j : a.root) :
      j ∈ A V ↔ (P).root j ∈ V := by simp [A]
  let result (V : AddSubgroup (Module.Dual ℝ a)) : Prop :=
    ∃ S : Finset a.root, (∀ j ∈ S, (P).root j ∈ V) ∧
      (↑S : Set a.root).Pairwise (P).IsStronglyOrthogonal ∧
      ∀ X ∈ compactRootSpanInAddSubgroup a φ V, (∀ j ∈ S, ⁅z j, X⁆ = 0) →
        X ∈ Submodule.span ℝ (z '' (↑S : Set a.root))
  have H (n : ℕ) (V : AddSubgroup (Module.Dual ℝ a)) (hn : (A V).card = n) : result V := by
    induction n using Nat.strong_induction_on generalizing V with
    | h n ih =>
      by_cases hne : (A V).Nonempty
      · obtain ⟨α, hαA, hmax'⟩ := (A V).exists_max_image B.rootLength hne
        have hα : (P).root α ∈ V := (hA V α).mp hαA
        have hmax (j : a.root) (hj : (P).root j ∈ V) :
            B.rootLength j ≤ B.rootLength α := hmax' j ((hA V j).mpr hj)
        let h := IsKilling.coroot α.1
        let W := V ⊓ (Module.Dual.eval ℝ a h).ker.toAddSubgroup
        have hWV : W ≤ V := inf_le_left
        have hsub : A W ⊆ A V := fun j hj ↦ (hA V j).mpr (hWV ((hA W j).mp hj))
        have hnot : α ∉ A W := by
          intro heq
          have hm := (hA W α).mp heq
          change (P).root α ∈ V ∧ (P).root α h = 0 at hm
          have htwo : (P).root α h = 2 := (P).pairing_same α
          have hc := hm.2
          rw [htwo] at hc
          norm_num at hc
        have hlt : (A W).card < n := by
          rw [← hn]
          exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨α, hαA, hnot⟩)
        obtain ⟨S, hS, hp, htail⟩ := ih (A W).card hlt W rfl
        obtain ⟨hs, hpair, hcent⟩ :=
          insert_maximal_root_selfCentralizing a B V α hα hmax ϑ ha φ hφ he hτ S hp hS htail
        exact ⟨insert α S, hs, hpair, hcent⟩
      · have hnone : {j : a.root | (P).root j ∈ V} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun j hj ↦ hne ⟨j, (hA V j).mpr hj⟩
        refine ⟨∅, by simp, by simp, ?_⟩
        intro X hX _
        have hx : X = 0 := by
          change X ∈ Submodule.span ℝ (z '' {j : a.root | (P).root j ∈ V}) at hX
          simpa only [hnone, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] using hX
        rw [hx]
        exact Submodule.zero_mem _
  exact H (A U).card U rfl

set_option backward.isDefEq.respectTransparency false in
/-- A prescribed root of maximal length among the roots in the additive
subgroup can be included in the strongly orthogonal family.

Blueprint: unitary_shimura.self_centralizing_compact_root_span
-/
theorem exists_stronglyOrthogonal_centralizer_containing_maximal
    (B : (P).RootPositiveForm ℤ) (U : AddSubgroup (Module.Dual ℝ a))
    (α : a.root) (hα : (P).root α ∈ U)
    (hmax : ∀ j, (P).root j ∈ U → B.rootLength j ≤ B.rootLength α)
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ h : a, ϑ (h : L) = -(h : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = ϑ (φ j X)) :
    let z (j : a.root) := normalizedRootGenerator (φ j)
    ∃ S : Finset a.root, α ∈ S ∧
      (∀ j ∈ S, (P).root j ∈ U) ∧
      (↑S : Set a.root).Pairwise (P).IsStronglyOrthogonal ∧
      ∀ X ∈ compactRootSpanInAddSubgroup a φ U, (∀ j ∈ S, ⁅z j, X⁆ = 0) →
        X ∈ Submodule.span ℝ (z '' (↑S : Set a.root)) := by
  classical
  let W := U ⊓ (Module.Dual.eval ℝ a (IsKilling.coroot α.1)).ker.toAddSubgroup
  obtain ⟨S, hS, hp, htail⟩ :=
    exists_stronglyOrthogonal_centralizer_in_compactRootSpanInAddSubgroup a B W ϑ ha φ hφ he hτ
  obtain ⟨hs, hpair, hcent⟩ :=
    insert_maximal_root_selfCentralizing a B U α hα hmax ϑ ha φ hφ he hτ S hp hS htail
  exact ⟨insert α S, Finset.mem_insert_self _ _, hs, hpair, hcent⟩

set_option backward.isDefEq.respectTransparency false in
/-- Within the span of compact generators for roots in a given subspace,
there is a family of pairwise strongly orthogonal roots such that every
vector commuting with their compact generators belongs to their span.

Blueprint: unitary_shimura.self_centralizing_compact_root_span
-/
theorem exists_stronglyOrthogonal_centralizer_in_compactRootSpan
    (B : (P).RootPositiveForm ℤ) (U : Submodule ℝ (Module.Dual ℝ a))
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ h : a, ϑ (h : L) = -(h : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = ϑ (φ j X)) :
    let z (j : a.root) := normalizedRootGenerator (φ j)
    ∃ S : Finset a.root, (∀ j ∈ S, (P).root j ∈ U) ∧
      (↑S : Set a.root).Pairwise (P).IsStronglyOrthogonal ∧
      ∀ X ∈ compactRootSpanIn a φ U, (∀ j ∈ S, ⁅z j, X⁆ = 0) →
        X ∈ Submodule.span ℝ (z '' (↑S : Set a.root)) :=
  exists_stronglyOrthogonal_centralizer_in_compactRootSpanInAddSubgroup
    a B U.toAddSubgroup ϑ ha φ hφ he hτ

/-- The compact generators of a finite family of pairwise strongly
orthogonal roots span their common centralizer in the fixed Lie algebra.

Blueprint: unitary_shimura.self_centralizing_compact_root_span
-/
theorem exists_selfCentralizing_span_of_stronglyOrthogonal_roots
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ h : a, ϑ (h : L) = -(h : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = ϑ (φ j X)) :
    let z (j : a.root) := normalizedRootGenerator (φ j)
    ∃ S : Finset a.root, (↑S : Set a.root).Pairwise (P).IsStronglyOrthogonal ∧
      ∀ X : fixedLieSubalgebra ϑ, (∀ j ∈ S, ⁅z j, (X : L)⁆ = 0) ↔
        (X : L) ∈ Submodule.span ℝ (z '' (↑S : Set a.root)) := by
  classical
  let z (j : a.root) := normalizedRootGenerator (φ j)
  let : HasCentralRadical ℝ L := hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
  obtain ⟨S, _, hp, hs⟩ := exists_stronglyOrthogonal_centralizer_in_compactRootSpan a
    ((P).posRootForm ℤ) ⊤ ϑ ha φ hφ he hτ
  have hspan : compactRootSpanIn a φ ⊤ = (fixedLieSubalgebra ϑ).toSubmodule := by
    change Submodule.span ℝ (z '' {j : a.root | (P).root j ∈ (⊤ : Submodule ℝ (Module.Dual ℝ a))}) = _
    rw [show {j : a.root | (P).root j ∈ (⊤ : Submodule ℝ (Module.Dual ℝ a))} = Set.univ by simp,
      Set.image_univ]
    exact span_normalizedRootGenerators_eq_fixed a ϑ ha φ hφ he hτ
  refine ⟨S, hp, fun X ↦ ⟨?_, ?_⟩⟩
  · exact hs X (hspan.symm ▸ X.property)
  · intro hX j hj
    have hle : Submodule.span ℝ (z '' (↑S : Set a.root)) ≤ (LieAlgebra.ad ℝ L (z j)).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l, hl, rfl⟩
      change ⁅z j, z l⁆ = 0
      by_cases heq : j = l
      · rw [heq, lie_self]
      · exact (normalizedRootGenerator_lie_eq_zero_of_stronglyOrthogonal a ϑ ha j l
          (hp hj hl heq) (φ j) (φ l) (hφ l) (he j) (he l) (hτ j) (hτ l)).1
    exact hle hX

end Langlands.RealCoveringGroups
