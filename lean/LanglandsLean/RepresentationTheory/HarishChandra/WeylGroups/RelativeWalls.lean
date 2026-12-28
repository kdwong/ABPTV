import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylLeviChamber

/-! # The distinct relative walls attached to a parameter -/

noncomputable section

open RootPairing TauCeti Module

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) (J : Set ι) (ξ : X)

/-- The coroot restricted to the Levi parameter space and normalized at ξ.

Blueprint: unitary_shimura.relative_walls
-/
def relativeForm (i : ι) : Dual ℝ (leviSpace P J) :=
  (P.toLinearMap ξ (P.coroot i))⁻¹ • (P.coroot' i).comp (leviSpace P J).subtype

/-- Equal normalized forms give a single relative wall.

Blueprint: unitary_shimura.relative_walls
-/
def relativeWalls : Finset (Dual ℝ (leviSpace P J)) := by
  classical
  exact (Finset.univ.filter fun i ↦ 0 < P.toLinearMap ξ (P.coroot i)).image
    (relativeForm P J ξ)

/-- The positive coroots outside the Levi give all the walls.

Blueprint: unitary_shimura.relative_walls
-/
theorem mem_relativeWalls (h : Dual ℝ (leviSpace P J)) :
    h ∈ relativeWalls P J ξ ↔ ∃ i, 0 < P.toLinearMap ξ (P.coroot i) ∧ relativeForm P J ξ i = h := by
  classical
  simp [relativeWalls]

/-- Common normalization at the base point.

Blueprint: unitary_shimura.relative_walls
-/
theorem relative_wall_one (hξ : ξ ∈ leviSpace P J) (t : ↥(relativeWalls P J ξ)) :
    t.val ⟨ξ,hξ⟩ = 1 := by
  obtain ⟨i,hi,he⟩ := (mem_relativeWalls _ _ _ _).mp t.property
  rw [← he]
  exact inv_mul_cancel₀ hi.ne'

omit [Fintype ι] in
/-- The relative wall has the sign of the original pairing.

Blueprint: unitary_shimura.relative_walls
-/
theorem relative_wall_sign {i : ι} (hi : 0 < P.toLinearMap ξ (P.coroot i)) (y : leviSpace P J) :
    (relativeForm P J ξ i y ≠ 0 ↔ P.toLinearMap y.val (P.coroot i) ≠ 0) ∧
    (relativeForm P J ξ i y < 0 ↔ P.toLinearMap y.val (P.coroot i) < 0) := by
  change ((P.toLinearMap ξ (P.coroot i))⁻¹ * P.toLinearMap y.val (P.coroot i) ≠ 0 ↔ _) ∧
    ((P.toLinearMap ξ (P.coroot i))⁻¹ * P.toLinearMap y.val (P.coroot i) < 0 ↔ _)
  refine ⟨by simp [hi.ne'],?_⟩
  constructor
  · intro h
    by_contra! he
    exact (not_lt.mpr (mul_nonneg (inv_pos.mpr hi).le he)) h
  · exact fun h ↦ mul_neg_of_pos_of_neg (inv_pos.mpr hi) h

end Langlands.RealCoveringGroups.StandardIntegral
