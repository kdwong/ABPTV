import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ExistGradedOpposite
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RelativeCentralizers
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedSemisimple

/-! # Construction of parabolic splittings throughout the relative arrangement -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {a : l}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {p q : Type*} [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  {A : Splitting e p} {B : Splitting e q}

/-- A splitting already determines the compact intersection of the Levi.

Blueprint: harish_chandra.regular_parabolic
-/
theorem Splitting.compact_intersection (A : Splitting e p) (X : l) (U : P.group.Lie)
    (h : e.b X = P.embedding U) : ∃ Z, e.di Z = U := by
  obtain ⟨Z,_,hZ⟩ := A.intersection (A.t X) U ((A.jt X).trans h)
  exact ⟨Z,hZ⟩

variable {V I : Type*} [AddCommGroup V] [Module ℝ V] {γ : I → Dual ℝ V}
  {D : V →ₗ[ℝ] g} {J : V →ₗ[ℝ] l}

set_option maxHeartbeats 1350000 in
/-- One parabolic pair and the relative weights determine the Levi of every regular point.

Blueprint: harish_chandra.regular_parabolic
-/
theorem HasRelativeWeights.regular_parabolic (h : HasRelativeWeights D γ)
    (hD : ∀ v, e.b (J v) = D v) (hf : ∀ v k, Q.adjoint k (J v) = J v)
    (ha : ∀ v (Z : l), ⁅J v,Z⁆ = 0)
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hθ : ∀ X, θ X = X ↔ ∃ U, P.embedding U = X)
    (ht : ∀ v, θ (D v) = -D v)
    {o : V} (ho : Opposite A B (J o)) (hp : ∀ i, γ i o ≠ 0)
    {x : V} (hx : ∀ i, γ i x ≠ 0) :
    ∃ S T : LieSubalgebra ℂ g, ∃ (U : Splitting e S) (W : Splitting e T),
      U.IsGradedBy (J x) ∧ W.IsGradedBy (-J x) ∧ Opposite U W (J x) := by
  refine exists_graded_opposite e (hf x) (ha x) ?_ ?_ A.compact_intersection θ hi hθ ?_
  · intro Y hY
    rw [hD] at hY
    suffices h : ∃ Z, Y = e.b Z from h.imp (fun _ he ↦ he.symm)
    apply (ho.centralizer Y).mp
    rw [hD]
    exact (h.centralizer_iff (x := x) (y := o) (fun i ↦ iff_of_false (hx i) (hp i)) Y).mp hY
  · rw [hD]
    exact h.real_spectrum x
  rw [hD,ht]

end Langlands.HarishChandra.Parabolic
