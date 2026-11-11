import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRootBasis
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootSubspaceCompactAdjoint

/-! # The centralizer of a maximal-length compact root direction -/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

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

set_option backward.isDefEq.respectTransparency false in
/-- In a span of compact generators, the centralizer of a generator of
maximal root length is its line plus the span of the orthogonal root
generators.

Blueprint: unitary_shimura.self_centralizing_compact_root_span
-/
theorem compactRootSpanIn_inf_ad_ker_of_maximal
    (B : (P).RootPositiveForm ℤ) (U : Submodule ℝ (Module.Dual ℝ a)) (α : a.root)
    (hmax : ∀ j, (P).root j ∈ U → B.rootLength j ≤ B.rootLength α) (hα : (P).root α ∈ U)
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ h : a, ϑ (h : L) = -(h : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = ϑ (φ j X)) :
    let Z := normalizedRootGenerator (φ α)
    let W := U ⊓ (Module.Dual.eval ℝ a (IsKilling.coroot α.1)).ker
    compactRootSpanIn a φ U ⊓ (LieAlgebra.ad ℝ L Z).ker =
      (ℝ ∙ Z) ⊔ compactRootSpanIn a φ W :=
  compactRootSpanInAddSubgroup_inf_ad_ker_of_maximal a B U.toAddSubgroup α hmax hα ϑ ha φ hφ he hτ

end Langlands.RealCoveringGroups
