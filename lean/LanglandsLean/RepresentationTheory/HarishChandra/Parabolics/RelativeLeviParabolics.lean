import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RelativeLeviFace
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RelativeLeviGroup
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RestrictCartan

/-! # The outer and inner parabolic splittings at a wall -/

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

set_option maxHeartbeats 1100000 in
/-- The Cartan involution on the centralizer reverses all the inducing directions.

Blueprint: harish_chandra.relative_levi_parabolics
-/
theorem involution (h : HasRelativeWeights D₀ γ)
    (hz : γ r z = 0) (hc : ∀ i, γ i z = 0 → i = r)
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hθ : ∀ X, θ X = X ↔ ∃ U, P.embedding U = X)
    (ht : ∀ v, θ (e₀.b (J v)) = -e₀.b (J v)) :
    ∃ φ : L.l ≃ₗ⁅ℂ⁆ L.l, Function.Involutive φ ∧
      (∀ X, L.j.b (φ X) = θ (L.j.b X)) ∧
      (∀ X, φ X = X ↔ ∃ U, L.Q.embedding U = X) ∧
      ∀ v, φ (L.n.b (J v)) = -L.n.b (J v) := by
  obtain ⟨φ,hφ,hj,hk⟩ := restrict_cartan (L.at_face h hz hc) L.compact θ hi hθ (ht z)
  refine ⟨φ,hφ,hj,hk,fun v ↦ L.j.faithful ?_⟩
  rw [hj,map_neg,← L.inclusion,ht]

set_option maxHeartbeats 1200000 in
/-- The common outer splitting depends only on a point of the open face.

Blueprint: harish_chandra.relative_levi_parabolics
-/
theorem outer (h : HasRelativeWeights D₀ γ)
    (hz : γ r z = 0) (hc : ∀ i, γ i z = 0 → i = r)
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hθ : ∀ X, θ X = X ↔ ∃ U, P.embedding U = X)
    (ht : ∀ v, θ (e₀.b (J v)) = -e₀.b (J v)) :
    ∃ S : LieSubalgebra ℂ g, ∃ U : Splitting L.j S, U.IsGradedBy (L.n.b (J z)) := by
  have he : L.j.b (L.n.b (J z)) = D₀ z := (L.inclusion _).symm
  refine exists_graded L.j (fun k ↦ L.fixed k z hz) (L.kernel z hz) ?_ ?_ L.compact θ hi hθ ?_
  · rw [he]
    exact fun X ↦ (L.at_face h hz hc X).mp
  · rw [he]
    exact h.real_spectrum z
  rw [he]
  exact ht z

variable {p q : Type*} [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  {A : Splitting e₀ p} {B : Splitting e₀ q} {o u : V}

set_option maxHeartbeats 1500000 in
/-- A transverse grading gives the two opposite inner parabolics.

Blueprint: harish_chandra.relative_levi_parabolics
-/
theorem inner (h : HasRelativeWeights D₀ γ)
    (hz : γ r z = 0) (hc : ∀ i, γ i z = 0 → i = r)
    (hf : ∀ v k, M.adjoint k (J v) = J v) (ha : ∀ v (Z : m), ⁅J v,Z⁆ = 0)
    (φ : L.l ≃ₗ⁅ℂ⁆ L.l) (hi : Function.Involutive φ)
    (hφ : ∀ X, φ X = X ↔ ∃ U, L.Q.embedding U = X)
    (ht : ∀ v, φ (L.n.b (J v)) = -L.n.b (J v))
    (hp : γ r o ≠ 0) (hu : γ r u ≠ 0) (ho : Opposite A B (J o)) :
    ∃ S T : LieSubalgebra ℂ L.l, ∃ (U : Splitting L.n S) (W : Splitting L.n T),
      U.IsGradedBy (J u) ∧ W.IsGradedBy (-J u) ∧ Opposite U W (J u) :=
  exists_graded_opposite L.n (hf u) (ha u) (fun X ↦ (L.inner_centralizer h hz hc hp hu ho X).mp)
    ((L.one_line h hz hc).real_spectrum u) (L.inner_compact A) φ hi hφ (ht u)

end RelativeLevi

end Langlands.HarishChandra.Parabolic
