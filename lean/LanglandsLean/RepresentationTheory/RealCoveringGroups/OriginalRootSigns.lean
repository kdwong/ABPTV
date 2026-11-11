import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRootSpaceTransport

/-!
# Opposite roots and equality of the original positive systems

The original Cartan-negating involution gives the original opposite
root through the actual root-space transport. Positivity on the
original positive roots then determines every original root sign.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

set_option backward.isDefEq.respectTransparency false in
/-- Negation of the original Cartan by the original Lie automorphism
produces the opposite of every original nonzero root.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_opposite_root_of_cartan_negation
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : ∀ X : a, θ (X : L) = -(X : L))
    (α : a.root) : ∃ β : a.root, ∀ X : a, β.1 X = -α.1 X := by
  have hmap : a.map θ.toLieHom = a := by
    ext Y
    constructor
    · rintro ⟨X, hX, rfl⟩
      change θ X ∈ a
      rw [hθ ⟨X, hX⟩]
      exact a.neg_mem hX
    · intro hY
      refine ⟨-Y, a.neg_mem hY, ?_⟩
      change θ (-Y) = Y
      rw [hθ ⟨-Y, a.neg_mem hY⟩, neg_neg]
  obtain ⟨q, hq, _⟩ := exists_original_rootEquiv_of_cartan_map θ a a hmap
  refine ⟨q α, ?_⟩
  intro X
  have hx : (θ.ofSubalgebras a a hmap) X = -X := Subtype.ext (hθ X)
  have heq := hq α X
  rw [hx, map_neg] at heq
  linarith

set_option backward.isDefEq.respectTransparency false in
/-- Positivity on all roots positive at the original regular direction
implies equality of all signs and regularity of the new direction.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem root_signs_eq_of_positive_imp_of_cartan_negation
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : ∀ X : a, θ (X : L) = -(X : L))
    (H₀ H : a) (hreg : ∀ α : a.root, α.1 H₀ ≠ 0)
    (hpositive : ∀ α : a.root, 0 < α.1 H₀ → 0 < α.1 H) :
    (∀ α : a.root, 0 < α.1 H ↔ 0 < α.1 H₀) ∧
      ∀ α : a.root, α.1 H ≠ 0 := by
  have hnegative (α : a.root) (hα : α.1 H₀ < 0) : α.1 H < 0 := by
    obtain ⟨β, hβ⟩ := exists_opposite_root_of_cartan_negation a θ hθ α
    have hp : 0 < β.1 H₀ := by rw [hβ]; linarith
    have h := hpositive β hp
    rw [hβ] at h
    linarith
  constructor
  · intro α
    constructor
    · intro hp
      by_contra hn
      have hneg : α.1 H₀ < 0 := lt_of_le_of_ne (le_of_not_gt hn) (hreg α)
      exact (not_lt_of_ge (le_of_lt hp)) (hnegative α hneg)
    · exact hpositive α
  · intro α
    rcases lt_or_gt_of_ne (hreg α) with hn | hp
    · exact (hnegative α hn).ne
    · exact (hpositive α hp).ne'

/-- Equality of the original positive-root index sets identifies their
literal sums of generalized root spaces, with the original Cartan.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem positiveRootSpaceSum_eq_of_root_signs
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra]
    (H J : a) (hsign : ∀ α : a.root, 0 < α.1 H ↔ 0 < α.1 J) :
    a.toSubmodule ⊔ (⨆ α : {α : a.root // 0 < α.1 H},
      (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) =
    a.toSubmodule ⊔ (⨆ α : {α : a.root // 0 < α.1 J},
      (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) := by
  congr 1
  apply le_antisymm
  · exact iSup_le fun α ↦ le_iSup_of_le ⟨α.1, (hsign α.1).mp α.property⟩ le_rfl
  · exact iSup_le fun α ↦ le_iSup_of_le ⟨α.1, (hsign α.1).mpr α.property⟩ le_rfl

end Langlands.RealCoveringGroups
