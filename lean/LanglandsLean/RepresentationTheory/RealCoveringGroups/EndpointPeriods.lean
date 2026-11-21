import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralDoubleCover

/-! Rotation periods over Cartan involutions. -/

noncomputable section

open RealCoveringGroup

namespace Langlands.RealCoveringGroups

/-- If the projected half-turn has square one, the full turn belongs to the
central kernel and the rotation has period dividing four pi. -/
theorem AlgebraicDoubleCover.rotation_two_and_four_pi
    {G E : Type*} [Group G] [Group E]
    (C : AlgebraicDoubleCover G E) (r : ℝ → E)
    (hr : ∀ s t, r (s + t) = r s * r t)
    (hπ : C.proj (r Real.pi) ^ 2 = 1) :
    (r (2 * Real.pi) = 1 ∨ r (2 * Real.pi) = C.z) ∧ r (4 * Real.pi) = 1 := by
  have hproj : C.proj (r (2 * Real.pi)) = 1 := by
    rw [two_mul, hr, map_mul, ← pow_two, hπ]
  have h₂ := (C.kernel_iff _).mp hproj
  refine ⟨h₂, ?_⟩
  rw [show 4 * Real.pi = 2 * Real.pi + 2 * Real.pi by ring, hr]
  rcases h₂ with h | h
  · rw [h, mul_one]
  · rw [h, C.z_mul_z]

end Langlands.RealCoveringGroups
