import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedRay
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.CartanWeightSpan

/-! # Restricted weights from one positive grading -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe w₀ κ γ ε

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

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]

set_option maxHeartbeats 1550000 in
/-- Positivity of one grading determines all the restricted weights in the radical.

Blueprint: unitary_shimura.graded_minimal_radical
-/
theorem CartanRootData.graded_minimal_radical
    (hc : ∃ δ : Dual ℝ X, (∀ j ∈ b.support, 0 < δ (R.root j)) ∧
      ∀ V ∈ Set.range i, V ≠ 0 → ∀ z : ℂ, ⁅e.b (C.H₀ (δ,0)),V⁆ = z • V → 0 < z.re) :
    ∃ D : Set g, Submodule.span ℂ (Set.range i) = Submodule.span ℂ D ∧
      ∀ V ∈ D, ∃ h : ι, ∃ c : ℝ, b.IsPos h ∧ 0 < c ∧
        ∀ y, ⁅e.b (C.H₀ (y,0)),V⁆ = ((c * y (R.root h) : ℝ) : ℂ) • V := by
  obtain ⟨δ,hd,hp⟩ := hc
  refine ⟨_,C.hr.weight_span,fun V hv ↦ ?_⟩
  obtain ⟨hV,hn,α,hα⟩ := hv
  have he (y) : ⁅e.b (C.H₀ (y,0)),V⁆ = α (y,0) • V := by rw [← C.hZ,hα]
  obtain ⟨j,c,hj,hc,h⟩ := C.restricted_ray hn (fun y ↦ α (y,0)) he hd (hp V hV hn _ (he δ))
  exact ⟨j,c,hj,hc,fun y ↦ by rw [he,h]⟩

end

section

variable (C : CartanPresentation b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]

/-- The same assertion for a Cartan presentation.

Blueprint: unitary_shimura.graded_minimal_radical
-/
theorem CartanPresentation.graded_minimal_radical
    (hc : ∃ δ : Dual ℝ X, (∀ j ∈ b.support, 0 < δ (R.root j)) ∧
      ∀ V ∈ Set.range i, V ≠ 0 → ∀ z : ℂ, ⁅e.b (C.H₀ (δ,0)),V⁆ = z • V → 0 < z.re) :
    ∃ D : Set g, Submodule.span ℂ (Set.range i) = Submodule.span ℂ D ∧
      ∀ V ∈ D, ∃ h : ι, ∃ c : ℝ, b.IsPos h ∧ 0 < c ∧
        ∀ y, ⁅e.b (C.H₀ (y,0)),V⁆ = ((c * y (R.root h) : ℝ) : ℂ) • V :=
  C.toCartanRootData.graded_minimal_radical hc

end

variable (C : CartanChamber.{w₀} b J A a i N)
include C

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]

/-- The same conclusion for a chamber equipped with its minimal walls.

Blueprint: unitary_shimura.graded_minimal_radical
-/
theorem CartanChamber.graded_minimal_radical
    (hc : ∃ δ : Dual ℝ X, (∀ j ∈ b.support, 0 < δ (R.root j)) ∧
      ∀ V ∈ Set.range i, V ≠ 0 → ∀ z : ℂ, ⁅e.b (C.H₀ (δ,0)),V⁆ = z • V → 0 < z.re) :
    ∃ D : Set g, Submodule.span ℂ (Set.range i) = Submodule.span ℂ D ∧
      ∀ V ∈ D, ∃ h : ι, ∃ c : ℝ, b.IsPos h ∧ 0 < c ∧
        ∀ y, ⁅e.b (C.H₀ (y,0)),V⁆ = ((c * y (R.root h) : ℝ) : ℂ) • V :=
  C.toCartanPresentation.graded_minimal_radical hc

end Langlands.RealCoveringGroups.StandardIntegral
