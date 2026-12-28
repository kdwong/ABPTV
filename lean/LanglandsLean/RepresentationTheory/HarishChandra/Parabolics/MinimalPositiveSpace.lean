import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedMinimalRadical
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PositivePartIwasawa

/-! # Equality with the whole positive subspace -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe κ γ ε

variable {ι X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y}
  {b : R.Base} {J : Set ι}
  {K : Type κ} {g : Type γ} {l : Type ε} {H p u : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}

variable {A : Splitting e p} {a : l} {i : u →ₗ⁅ℂ⁆ g} {N : Set l}

section

variable (C : CartanRootData b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Real and imaginary split coordinates after embedding into the ambient Lie algebra.

Blueprint: unitary_shimura.minimal_positive_space
-/
theorem CartanRootData.complex_coordinates (y z : Dual ℝ X) :
    e.b (C.H₀ (y,z)) = e.b (C.H₀ (y,0)) + Complex.I • e.b (C.H₀ (z,0)) := by
  rw [← C.hZ,← C.hZ,← C.hZ,C.coordinates.2.2.1]
  change C.j ((C.Z (y,0)).val + Complex.I • (C.Z (z,0)).val) = _
  rw [map_add,map_smul]

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]

set_option maxHeartbeats 2250000 in
/-- The radical in the presentation is the positive subspace at every interior point.

Blueprint: unitary_shimura.minimal_positive_space
-/
theorem CartanRootData.minimal_positive_space
    (θ : g ≃ₗ⁅ℂ⁆ g) (hK : ∀ U, θ (P.embedding U) = P.embedding U)
    (ht : ∀ x, θ (e.b (C.H₀ (x,0))) = -e.b (C.H₀ (x,0)))
    (hc : ∃ δ : Dual ℝ X, (∀ j ∈ b.support, 0 < δ (R.root j)) ∧
      ∀ V ∈ Set.range i, V ≠ 0 → ∀ z : ℂ, ⁅e.b (C.H₀ (δ,0)),V⁆ = z • V → 0 < z.re)
    {x : Dual ℝ X} (hx : ∀ j ∈ b.support, 0 < x (R.root j)) :
    LinearMap.range i.toLinearMap = positivePart (e.b (C.H₀ (x,0))) := by
  refine positive_part_of_sum θ (ht x) ?_ ?_
  · obtain ⟨S,hs,hu⟩ := C.graded_minimal_radical hc
    have hl : LinearMap.range i.toLinearMap ≤ Submodule.span ℂ (Set.range i) :=
      fun _ h ↦ Submodule.subset_span h
    refine hl.trans (hs.le.trans (Submodule.span_le.mpr ?_))
    intro V hv
    obtain ⟨j,c,hj,hc',he⟩ := hu V hv
    exact Submodule.subset_span ⟨_,mul_pos hc' (restricted_strict hx hj),he x⟩
  intro V
  obtain ⟨⟨y,z⟩,W,U,he⟩ := C.hb V
  refine ⟨i W,⟨W,rfl⟩,e.b (C.H₀ (y,z)),P.embedding U,?_,?_,hK U,?_⟩
  · rw [← C.hZ,← C.hZ,← C.j.map_lie]
    have hh : ⁅(C.Z (x,0)).val,(C.Z (y,z)).val⁆ = 0 :=
      congrArg Subtype.val (trivial_lie_zero C.t C.t (C.Z (x,0)) (C.Z (y,z)))
    rw [hh,map_zero]
  · rw [C.complex_coordinates,map_add,map_smul,ht,ht,smul_neg,neg_add]
  rw [he,add_comm (i W)]

end

section

variable (C : CartanPresentation b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The same assertion for a Cartan presentation.

Blueprint: unitary_shimura.minimal_positive_space
-/
theorem CartanPresentation.complex_coordinates (y z : Dual ℝ X) :
    e.b (C.H₀ (y,z)) = e.b (C.H₀ (y,0)) + Complex.I • e.b (C.H₀ (z,0)) :=
  C.toCartanRootData.complex_coordinates y z

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]

/-- The same assertion for a Cartan presentation.

Blueprint: unitary_shimura.minimal_positive_space
-/
theorem CartanPresentation.minimal_positive_space
    (θ : g ≃ₗ⁅ℂ⁆ g) (hK : ∀ U, θ (P.embedding U) = P.embedding U)
    (ht : ∀ x, θ (e.b (C.H₀ (x,0))) = -e.b (C.H₀ (x,0)))
    (hc : ∃ δ : Dual ℝ X, (∀ j ∈ b.support, 0 < δ (R.root j)) ∧
      ∀ V ∈ Set.range i, V ≠ 0 → ∀ z : ℂ, ⁅e.b (C.H₀ (δ,0)),V⁆ = z • V → 0 < z.re)
    {x : Dual ℝ X} (hx : ∀ j ∈ b.support, 0 < x (R.root j)) :
    LinearMap.range i.toLinearMap = positivePart (e.b (C.H₀ (x,0))) :=
  C.toCartanRootData.minimal_positive_space θ hK ht hc hx

end

end Langlands.RealCoveringGroups.StandardIntegral
