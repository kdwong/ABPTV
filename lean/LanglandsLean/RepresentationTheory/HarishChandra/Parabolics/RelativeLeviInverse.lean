import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RelativeLeviFace
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PositiveInverse

/-! # Identifying each side of a wall with an inverse image -/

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

/-- A genuine weight line makes each transverse direction noncentral in the wall Levi.

Blueprint: harish_chandra.relative_levi_inverse
-/
theorem noncentral {u : V} (hu : γ r u ≠ 0)
    (hn : ∃ X : g, X ≠ 0 ∧ ∃ c : ℝ, c ≠ 0 ∧
      ∀ v, ⁅e₀.b (J v),X⁆ = ((c * γ r v : ℝ) : ℂ) • X) :
    ∃ Y : L.l, ⁅L.n.b (J u),Y⁆ ≠ 0 := by
  obtain ⟨X,hX,c,hc,he⟩ := hn
  obtain ⟨Y,rfl⟩ := (L.centralizer X).mp (fun v hv ↦ by
    rw [he,hv,mul_zero,Complex.ofReal_zero,zero_smul])
  refine ⟨Y,fun hh ↦ ?_⟩
  have h := he u
  rw [L.inclusion,← L.j.b.map_lie,hh,map_zero] at h
  exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero hc hu)) hX h.symm

set_option maxHeartbeats 1150000 in
/-- The graded graph of a chamber is the composite of its two parabolic graphs.

Blueprint: harish_chandra.relative_levi_inverse
-/
theorem inverse {p q b : Type*} [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
    [LieRing b] [LieAlgebra ℂ b] {A : Splitting e₀ p} {U : Splitting L.j q}
    {B : Splitting L.n b} {x u : V} (h : HasRelativeWeights D₀ γ)
    (hz : γ r z = 0) (he : ∀ i, i ≠ r → 0 < γ i x * γ i z)
    (hu : 0 < γ r x * γ r u) (hA : A.IsGradedBy (J x))
    (hU : U.IsGradedBy (L.n.b (J z))) (hB : B.IsGradedBy (J u)) :
    IsInverseParabolic A U B := by
  have hc (i) (hi : γ i z = 0) : i = r := by
    by_contra hne
    have ht := he i hne
    rw [hi,mul_zero] at ht
    exact (lt_irrefl 0) ht
  refine inverse_of_positive_sum L.group L.inclusion hA hU hB ?_
  rw [← L.inclusion]
  exact h.positive_face (J := D₁) L.j.faithful (fun v ↦ (L.inclusion _).symm)
    (L.at_face h hz hc) hz he hu

end RelativeLevi

end Langlands.HarishChandra.Parabolic
