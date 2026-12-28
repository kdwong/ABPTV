import LanglandsLean.RepresentationTheory.HarishChandra.Modules.CentralPart
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PositivePart

/-! # Positive subspaces and a split central summand -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

open Parabolic

variable {K g g₁ : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [LieRing g₁] [LieAlgebra ℂ g₁]
  {P₁ : HarishChandraPair K g₁} {P : HarishChandraPair K g}
  {r : g₁ →ₗ⁅ℂ⁆ g} {j : g →ₗ⁅ℂ⁆ g₁}

namespace IsCentralSplitting
variable (h : IsCentralSplitting P₁ P r j)
include h

/-- The section identifies every positive direction in the larger Lie algebra.

Blueprint: harish_chandra.central_positive
-/
theorem positive_section {b X : g₁} (hx : X ∈ positivePart b) : j (r X) = X := by
  suffices he : centralPart r j X = 0 from (sub_eq_zero.mp he).symm
  induction hx using Submodule.span_induction with
  | mem Y hy =>
    obtain ⟨c,hc,hY⟩ := hy
    have he := h.part_bracket b Y
    rw [hY,map_smul] at he
    exact (smul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr hc.ne')
  | zero => exact map_zero _
  | add X Y _ _ hX hY => rw [map_add,hX,hY,add_zero]
  | smul z X _ hX => rw [map_smul,hX,smul_zero]

/-- Changing the grading by a central vector leaves every positive weight unchanged.

Blueprint: harish_chandra.central_positive
-/
theorem positive_lift {b : g₁} {X : g} (hx : X ∈ positivePart (r b)) :
    j X ∈ positivePart b := by
  have he (Y : g₁) : ⁅b,Y⁆ = ⁅j (r b),Y⁆ := by
    have H := h.central _ (h.part_kernel b) Y
    change ⁅b - j (r b),Y⁆ = 0 at H
    rw [sub_lie,sub_eq_zero] at H
    exact H
  have ht : positivePart (j (r b)) = positivePart b := by
    unfold positivePart
    simp only [he]
  rw [← ht]
  exact positivePart_map j hx

/-- The Lie section carries the original compact Lie algebra into the new one.

Blueprint: harish_chandra.central_positive
-/
theorem compact_section (U : P.group.Lie) : ∃ V, P₁.embedding V = j (P.embedding U) := by
  have he {G₁ G : ComplexAffineGroup K} (e : G₁ = G) (p : G.Lie → Prop)
      (hp : ∀ Y : G₁.Lie, p (e ▸ Y)) : ∀ Y, p Y := by subst G;exact hp
  refine he h.group (fun Y ↦ ∃ V, P₁.embedding V = j (P.embedding Y)) ?_ U
  intro Z
  exact ⟨Z,by rw [← h.compact,h.preserves]⟩

end IsCentralSplitting

end Langlands.HarishChandra
