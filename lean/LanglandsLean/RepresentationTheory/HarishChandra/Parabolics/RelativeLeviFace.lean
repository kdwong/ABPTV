import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RelativeLevi
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PositiveFace
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedSemisimple

/-! # Centralizers of outer and inner grading elements -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

universe w

variable {V K C g m : Type*} [Group K] [Group C] [AddCommGroup V] [Module ℝ V]
  [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
  {P : HarishChandraPair K g} {M : HarishChandraPair C m}
  {e₀ : PairEmbedding M P} {J : V →ₗ[ℝ] m} {f : Dual ℝ V}

namespace RelativeLevi

variable {I : Type*} {γ : I → Dual ℝ V} {r : I} {z : V}
  (L : RelativeLevi.{w} e₀ J (γ r))

set_option quotPrecheck false
local notation "D₀" => ((e₀.b.toLinearMap.restrictScalars ℝ).comp J)
local notation "D₁" => ((L.n.b.toLinearMap.restrictScalars ℝ).comp J)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The entire wall and any point in its open face give the same centralizer.

Blueprint: harish_chandra.relative_levi_face
-/
theorem at_face (h : HasRelativeWeights D₀ γ)
    (hz : γ r z = 0) (hc : ∀ i, γ i z = 0 → i = r)
    (X : g) : ⁅D₀ z,X⁆ = 0 ↔ ∃ Y, L.j.b Y = X := by
  rw [← L.centralizer]
  refine ⟨fun hx v hv ↦ h.centralizes (x := z) (y := v) ?_ hx,fun h ↦ h z hz⟩
  intro i hi
  rw [hc i hi,hv]

/-- Inside the larger Levi only the separating weight line remains.

Blueprint: harish_chandra.relative_levi_face
-/
theorem one_line (h : HasRelativeWeights D₀ γ)
    (hz : γ r z = 0) (hc : ∀ i, γ i z = 0 → i = r) :
    HasRelativeWeights D₁ (fun _ : Unit ↦ γ r) :=
  h.restrict_to_face L.j.faithful (fun v ↦ (L.inclusion (J v)).symm) (L.at_face h hz hc) hc

set_option maxHeartbeats 900000 in
/-- Any transverse parameter has centralizer the original Levi within the wall Levi.

Blueprint: harish_chandra.relative_levi_face
-/
theorem inner_centralizer {p q : Type*} [LieRing p] [LieAlgebra ℂ p]
    [LieRing q] [LieAlgebra ℂ q] {A : Splitting e₀ p} {B : Splitting e₀ q}
    (h : HasRelativeWeights D₀ γ)
    (hz : γ r z = 0) (hc : ∀ i, γ i z = 0 → i = r)
    {o u : V} (hp : γ r o ≠ 0) (hu : γ r u ≠ 0) (ho : Opposite A B (J o))
    (Y : L.l) : ⁅L.n.b (J u),Y⁆ = 0 ↔ ∃ X, L.n.b X = Y := by
  have ht : ⁅L.n.b (J u),Y⁆ = 0 ↔ ⁅L.n.b (J o),Y⁆ = 0 :=
    (L.one_line h hz hc).centralizer_iff (x := u) (y := o) (fun _ ↦ iff_of_false hu hp) Y
  rw [ht]
  constructor
  · intro hY
    have he : ⁅e₀.b (J o),L.j.b Y⁆ = 0 := by
      rw [L.inclusion,← L.j.b.map_lie,hY,map_zero]
    obtain ⟨X,hX⟩ := (ho.centralizer _).mp he
    rw [L.inclusion] at hX
    exact ⟨X,L.j.faithful hX.symm⟩
  rintro ⟨X,rfl⟩
  rw [← L.n.b.map_lie,ho.central,map_zero]

end RelativeLevi

end Langlands.HarishChandra.Parabolic
