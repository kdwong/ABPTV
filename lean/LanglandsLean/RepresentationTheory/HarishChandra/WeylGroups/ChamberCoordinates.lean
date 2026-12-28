import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanChamber
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.ComplexSplitCoordinates

/-! # The real split coordinates of a Cartan chamber -/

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

set_option maxHeartbeats 1100000 in
/-- Real linearity, complex extension and reality of the real root values.

Blueprint: unitary_shimura.chamber_coordinates
-/
theorem CartanRootData.coordinates :
    (∀ y z, C.Z (y-z,0) = C.Z (y,0) - C.Z (z,0)) ∧
    (∀ (r : ℝ) y, C.Z (r • y,0) = (r : ℂ) • C.Z (y,0)) ∧
    (∀ y z, C.Z (y,z) = C.Z (y,0) + Complex.I • C.Z (z,0)) ∧
    ∀ y (k : C.t.root), ∃ r : ℝ, k.val (C.Z (y,0)) = (r : ℂ) := by
  obtain ⟨B,hB⟩ := C.compatible
  refine complex_split_coordinates B C.Z ?_
  intro k hk
  obtain ⟨v,_,hv⟩ := hB k hk
  exact ⟨v,hv⟩

/-- The positive restrictions of the simple roots on real split directions.

Blueprint: unitary_shimura.chamber_coordinates
-/
theorem CartanRootData.positive_base :
    ∃ B : (IsKilling.rootSystem C.t).Base, ∀ k ∈ B.support,
      (∀ y, k.val (C.Z (y,0)) = 0) ∨
        ∃ i, b.IsPos i ∧ ∃ c : ℝ, 0 ≤ c ∧
          ∀ y, k.val (C.Z (y,0)) = (↑(c * y (R.root i)) : ℂ) := by
  obtain ⟨B,hB⟩ := C.compatible
  refine ⟨B,fun k hk ↦ ?_⟩
  obtain ⟨v,h,hv⟩ := hB k hk
  rcases h with rfl | ⟨i,hi,c,hc,rfl⟩
  · left
    intro y
    rw [hv,splitValue_real,map_zero,Complex.ofReal_zero]
  exact Or.inr ⟨i,hi,c,hc,fun y ↦ by rw [hv,splitValue_real,map_smul,smul_eq_mul]⟩

end

section

variable (C : CartanPresentation b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The same assertion for a Cartan presentation.

Blueprint: unitary_shimura.chamber_coordinates
-/
theorem CartanPresentation.coordinates :
    (∀ y z, C.Z (y-z,0) = C.Z (y,0) - C.Z (z,0)) ∧
    (∀ (r : ℝ) y, C.Z (r • y,0) = (r : ℂ) • C.Z (y,0)) ∧
    (∀ y z, C.Z (y,z) = C.Z (y,0) + Complex.I • C.Z (z,0)) ∧
    ∀ y (k : C.t.root), ∃ r : ℝ, k.val (C.Z (y,0)) = (r : ℂ) :=
  C.toCartanRootData.coordinates

/-- The same assertion for a Cartan presentation.

Blueprint: unitary_shimura.chamber_coordinates
-/
theorem CartanPresentation.positive_base :
    ∃ B : (IsKilling.rootSystem C.t).Base, ∀ k ∈ B.support,
      (∀ y, k.val (C.Z (y,0)) = 0) ∨
        ∃ i, b.IsPos i ∧ ∃ c : ℝ, 0 ≤ c ∧
          ∀ y, k.val (C.Z (y,0)) = (↑(c * y (R.root i)) : ℂ) :=
  C.toCartanRootData.positive_base

end

variable (C : CartanChamber.{w₀} b J A a i N)
include C

/-- The same conclusion for a chamber equipped with its minimal walls.

Blueprint: unitary_shimura.chamber_coordinates
-/
theorem CartanChamber.coordinates :
    (∀ y z, C.Z (y-z,0) = C.Z (y,0) - C.Z (z,0)) ∧
    (∀ (r : ℝ) y, C.Z (r • y,0) = (r : ℂ) • C.Z (y,0)) ∧
    (∀ y z, C.Z (y,z) = C.Z (y,0) + Complex.I • C.Z (z,0)) ∧
    ∀ y (k : C.t.root), ∃ r : ℝ, k.val (C.Z (y,0)) = (r : ℂ) :=
  C.toCartanPresentation.coordinates

/-- The same conclusion for a chamber equipped with its minimal walls.

Blueprint: unitary_shimura.chamber_coordinates
-/
theorem CartanChamber.positive_base :
    ∃ B : (IsKilling.rootSystem C.t).Base, ∀ k ∈ B.support,
      (∀ y, k.val (C.Z (y,0)) = 0) ∨
        ∃ i, b.IsPos i ∧ ∃ c : ℝ, 0 ≤ c ∧
          ∀ y, k.val (C.Z (y,0)) = (↑(c * y (R.root i)) : ℂ) :=
  C.toCartanPresentation.positive_base

end Langlands.RealCoveringGroups.StandardIntegral
