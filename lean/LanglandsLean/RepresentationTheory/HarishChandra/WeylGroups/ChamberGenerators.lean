import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanChamber

/-! # Changes of the generators of the minimal Levi nilradical -/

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

variable (C : CartanChamber.{w₀} b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The Iwasawa generators have positive degree in the Levi.

Blueprint: unitary_shimura.chamber_generators
-/
theorem CartanChamber.levi_generators :
    ∀ Y ∈ (C.S₁ : Set l), ∃ (Z : l) (c : ℂ), c ≠ 0 ∧ ⁅Z,Y⁆ = c • Y := by
  intro Y hY
  obtain ⟨_,_,n,hn,_,he,_⟩ := C.hJ.pairs Y hY
  exact ⟨_,_,Nat.cast_ne_zero.mpr hn.ne',he⟩

/-- Change of spanning set within the Levi.

Blueprint: unitary_shimura.chamber_generators
-/
theorem CartanChamber.levi_span : Submodule.span ℂ (C.S₁ : Set l) = Submodule.span ℂ N :=
  C.hJ.span.symm.trans C.hi₁

/-- The same change of generators leaves the ambient radical unchanged.

Blueprint: unitary_shimura.chamber_generators
-/
theorem CartanChamber.generators_span :
    Submodule.span ℂ (Set.range i) =
      Submodule.span ℂ (A.positiveDirections a ∪ e.b '' (C.S₁ : Set l)) := by
  have he := congrArg (Submodule.map e.b.toLinearMap) C.levi_span
  rw [Submodule.map_span,Submodule.map_span] at he
  rw [C.hi,Submodule.span_union,Submodule.span_union]
  exact congrArg (fun V : Submodule ℂ g ↦ Submodule.span ℂ (A.positiveDirections a) ⊔ V) he.symm

end Langlands.RealCoveringGroups.StandardIntegral
