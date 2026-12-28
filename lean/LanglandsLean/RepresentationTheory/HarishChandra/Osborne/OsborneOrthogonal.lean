import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneDiagonal
import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneCoordinates
import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneCovariant

/-! # The Killing orthogonal criterion for finite generation -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {P : HarishChandraPair K g}
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  [HasCentralRadical ℂ g] {u : Type*} [LieRing u] [LieAlgebra ℂ u] (i : u →ₗ⁅ℂ⁆ g)

set_option quotPrecheck false
local notation "L₀" => (LinearMap.range i.toLinearMap ⊔ LinearMap.range P.embedding.toLinearMap ⊔
  P.adjoint.invariants)

/-- A good filtration exists for a reductive Lie algebra
when the Killing orthogonal acts diagonally.

Blueprint: harish_chandra.osborne_orthogonal
-/
theorem good_of_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι ℂ g)
    (h : IsHarishChandraModule P ρ σ)
    (hz : LinearMap.ker (killingForm ℂ g) ≤ L₀)
    (hd : ∀ X, (∀ Y ∈ L₀, killingForm ℂ g X Y = 0) →
      ∀ j l, j ≠ l → LinearMap.toMatrix e e (ad ℂ g X) j l = 0) :
    HasGoodFiltration σ i := by
  have := P.finite
  obtain ⟨A,he,ha⟩ := adjoint_coordinates P e
  obtain ⟨hd',hs⟩ := diagonal_span _ hz e A he hd
  refine good_of_matrix i A h (fun k ↦ ?_) hd' hs
  refine ⟨_,_,?_,?_,ha k⟩
  · rw [← LinearMap.toMatrix_mul,← map_mul,inv_mul_cancel,map_one,LinearMap.toMatrix_one]
  · rw [← LinearMap.toMatrix_mul,← map_mul,mul_inv_cancel,map_one,LinearMap.toMatrix_one]

/-- The covariant matrix is automatic for a reductive Lie algebra
when the Killing orthogonal acts diagonally.

Blueprint: harish_chandra.osborne_orthogonal
-/
theorem finite_of_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι ℂ g)
    (h : IsHarishChandraModule P ρ σ)
    (hz : LinearMap.ker (killingForm ℂ g) ≤ L₀)
    (hd : ∀ X, (∀ Y ∈ L₀, killingForm ℂ g X Y = 0) →
      ∀ j l, j ≠ l → LinearMap.toMatrix e e (ad ℂ g X) j l = 0) :
    IsFinitelyGeneratedLieAction (σ.comp i) := by
  have := P.finite
  exact (good_of_diagonal i e h hz hd).finite

end Langlands.HarishChandra.Osborne
