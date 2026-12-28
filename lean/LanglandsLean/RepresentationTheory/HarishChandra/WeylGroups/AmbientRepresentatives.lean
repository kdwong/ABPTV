import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanChamber

/-! # Representatives of the full restricted Weyl group -/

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

variable [Fintype ι] [R.IsCrystallographic] [R.IsReduced]

/-- The action on the real and imaginary parts is precomposition by the word.

Blueprint: unitary_shimura.ambient_representatives
-/
theorem CartanRootData.representative (w : R.weylGroup) :
    ∃ k, ∀ y, P.adjoint k (e.b (C.H₀ y)) = e.b (C.H₀ (splitPull R w y)) := by
  obtain ⟨L,rfl⟩ := exists_wordProd_eq R b w
  induction L with
  | nil =>
    refine ⟨1,fun y ↦ ?_⟩
    rw [wordProd_nil,splitPull_one,map_one,End.one_apply]
  | cons j L ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨l,hl⟩ := C.simple j
    refine ⟨k * l,fun y ↦ ?_⟩
    rw [wordProd_cons,splitPull_mul,map_mul,End.mul_apply,hl,hk]

end

section

variable (C : CartanPresentation b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Fintype ι] [R.IsCrystallographic] [R.IsReduced]

/-- The same assertion for a Cartan presentation.

Blueprint: unitary_shimura.ambient_representatives
-/
theorem CartanPresentation.representative (w : R.weylGroup) :
    ∃ k, ∀ y, P.adjoint k (e.b (C.H₀ y)) = e.b (C.H₀ (splitPull R w y)) :=
  C.toCartanRootData.representative w

end

variable (C : CartanChamber.{w₀} b J A a i N)
include C

variable [Fintype ι] [R.IsCrystallographic] [R.IsReduced]

/-- The same conclusion for a chamber equipped with its minimal walls.

Blueprint: unitary_shimura.ambient_representatives
-/
theorem CartanChamber.representative (w : R.weylGroup) :
    ∃ k, ∀ y, P.adjoint k (e.b (C.H₀ y)) = e.b (C.H₀ (splitPull R w y)) :=
  C.toCartanPresentation.representative w

end Langlands.RealCoveringGroups.StandardIntegral
