import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRootSpaceTransport
import Mathlib.Order.SupIndep

/-!
# Positive root signs from the original Borel Lie image

The original generalized root spaces are independent. A nonzero root
space lies in the original Cartan-plus-positive-root sum exactly when
its root is positive on the original direction. Equality of these actual
Lie images therefore determines the original positive systems.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [LieRing M] [LieAlgebra ℝ M] [FiniteDimensional ℝ M]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The original nonzero root space is included in the original
Cartan-plus-positive-root Lie image exactly when its root is positive.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem rootSpace_le_positiveRootSpaceSum_iff
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] (H : a) (α : a.root) :
    (rootSpace a (α.1 : a → ℝ)).toSubmodule ≤
        a.toSubmodule ⊔ (⨆ β : {β : a.root // 0 < β.1 H},
          (rootSpace a (β.1.1 : a → ℝ)).toSubmodule) ↔ 0 < α.1 H := by
  classical
  constructor
  · intro hle
    by_contra hn
    let weights : Set (a → ℝ) := {χ | χ = 0 ∨ ∃ β : a.root, 0 < β.1 H ∧
      (β.1 : a → ℝ) = χ}
    let W := fun χ : a → ℝ ↦ (rootSpace a χ).toSubmodule
    have hind : iSupIndep W := by
      rw [LieSubmodule.iSupIndep_toSubmodule]
      exact LieModule.iSupIndep_genWeightSpace ℝ a L
    have hα : (α.1 : a → ℝ) ∉ weights := by
      rintro (hz | ⟨β, hβ, hβα⟩)
      · exact a.isNonZero_coe_root α hz
      · exact hn ((congrFun hβα H) ▸ hβ)
    have hdis : Disjoint (W (α.1 : a → ℝ)) (⨆ χ ∈ weights, W χ) :=
      hind.disjoint_biSup hα
    have hsum : a.toSubmodule ⊔ (⨆ β : {β : a.root // 0 < β.1 H},
        (rootSpace a (β.1.1 : a → ℝ)).toSubmodule) ≤ ⨆ χ ∈ weights, W χ := by
      refine sup_le ?_ (iSup_le fun β ↦ ?_)
      · have hz : (0 : a → ℝ) ∈ weights := Or.inl rfl
        have hw : (rootSpace a (0 : a → ℝ)).toSubmodule = a.toSubmodule := by
          rw [rootSpace_zero_eq, LieSubalgebra.coe_toLieSubmodule]
        rw [← hw]
        exact le_iSup_of_le (0 : a → ℝ) (le_iSup_of_le hz le_rfl)
      · have hβ : (β.1.1 : a → ℝ) ∈ weights := Or.inr ⟨β.1, β.2, rfl⟩
        exact le_iSup_of_le (β.1.1 : a → ℝ) (le_iSup_of_le hβ le_rfl)
    have hzero : (rootSpace a (α.1 : a → ℝ)).toSubmodule = ⊥ :=
      disjoint_self.mp (hdis.mono_right (hle.trans hsum))
    obtain ⟨X, hX, hXne⟩ := α.1.exists_ne_zero
    have hxzero : X = 0 := by
      have h := hX
      change X ∈ (rootSpace a (α.1 : a → ℝ)).toSubmodule at h
      rw [hzero, Submodule.mem_bot] at h
      exact h
    exact hXne hxzero
  · intro hα
    exact (le_iSup (fun β : {β : a.root // 0 < β.1 H} ↦
      (rootSpace a (β.1.1 : a → ℝ)).toSubmodule) ⟨α, hα⟩).trans le_sup_right

/-- Equality of the original positive Borel Lie images determines all
the original positive-root signs, without a regularity assumption.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem positive_root_signs_of_positiveRootSpaceSum_eq
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] (H J : a)
    (h : a.toSubmodule ⊔ (⨆ α : {α : a.root // 0 < α.1 H},
      (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) =
        a.toSubmodule ⊔ (⨆ α : {α : a.root // 0 < α.1 J},
          (rootSpace a (α.1.1 : a → ℝ)).toSubmodule)) :
    ∀ α : a.root, 0 < α.1 H ↔ 0 < α.1 J := by
  intro α
  rw [← rootSpace_le_positiveRootSpaceSum_iff a H α,
    ← rootSpace_le_positiveRootSpaceSum_iff a J α, h]

set_option backward.isDefEq.respectTransparency false in
/-- A prescribed original Cartan equivalence that maps the original
positive Borel Lie images automatically has the original root signs.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem positive_root_signs_of_mapped_borelLieImage
    (e : L ≃ₗ⁅ℝ⁆ M) (a : LieSubalgebra ℝ L) (b : LieSubalgebra ℝ M)
    [a.IsCartanSubalgebra] [b.IsCartanSubalgebra]
    (hmap : a.map e.toLieHom = b) (H : a) (J : b)
    (hB : (a.toSubmodule ⊔ (⨆ α : {α : a.root // 0 < α.1 H},
      (rootSpace a (α.1.1 : a → ℝ)).toSubmodule)).map e.toLinearEquiv.toLinearMap =
        b.toSubmodule ⊔ (⨆ β : {β : b.root // 0 < β.1 J},
          (rootSpace b (β.1.1 : b → ℝ)).toSubmodule)) :
    ∀ β : b.root, 0 < β.1 ((e.ofSubalgebras a b hmap) H) ↔ 0 < β.1 J := by
  apply positive_root_signs_of_positiveRootSpaceSum_eq b
    ((e.ofSubalgebras a b hmap) H) J
  rw [← positiveRootSpaceSum_map_of_lieEquiv e a b hmap H]
  exact hB

end Langlands.RealCoveringGroups
