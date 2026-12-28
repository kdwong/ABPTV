import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberInvolution
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalPositiveSpace

/-! # The real split maps of the Lie algebra and a standard Levi -/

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

variable (C : CartanRootData b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1250000 in
/-- Construct the compatible pair of real split maps.

Blueprint: unitary_shimura.root_split_maps
-/
theorem CartanRootData.split_maps :
    ∃ (D : Dual ℝ X →ₗ[ℝ] l) (E : Dual ℝ X →ₗ[ℝ] g),
      (∀ x, D x = C.H₀ (x,0)) ∧ (∀ x, E x = e.b (D x)) ∧
      (∀ x y, ⁅D x,D y⁆ = 0) ∧ ∀ x y, ⁅E x,E y⁆ = 0 := by
  obtain ⟨L,hL,hl⟩ := C.split_coordinates
  let E := -L
  have he (x) : e.b (C.H₀ (x,0)) = E x := by
    rw [show E x = -L x from rfl,hL,neg_neg]
  let D : Dual ℝ X →ₗ[ℝ] l :=
    { toFun := fun x ↦ C.H₀ (x,0)
      map_add' := fun x y ↦ e.faithful (by rw [he,map_add,map_add,he,he])
      map_smul' := fun c x ↦ e.faithful (by
        change e.b (C.H₀ (c • x,0)) = e.b (c • C.H₀ (x,0))
        rw [he,map_smul,← Complex.coe_smul,← Complex.coe_smul,map_smul,he]) }
  have hc (x y) : ⁅E x,E y⁆ = 0 := by
    change ⁅-L x,-L y⁆ = 0
    rw [neg_lie,lie_neg,neg_neg]
    exact hl _ (Submodule.subset_span ⟨x,rfl⟩) _ (Submodule.subset_span ⟨y,rfl⟩)
  refine ⟨D,E,fun _ ↦ rfl,fun x ↦ (he x).symm,fun x y ↦ e.faithful ?_,hc⟩
  change e.b ⁅C.H₀ (x,0),C.H₀ (y,0)⁆ = e.b 0
  rw [e.b.map_lie,he,he,hc,map_zero]

variable {D : Dual ℝ X →ₗ[ℝ] l} {E : Dual ℝ X →ₗ[ℝ] g}
  (hD : ∀ x, D x = C.H₀ (x,0)) (hE : ∀ x, E x = e.b (D x))

include hD

/-- The complexified split map takes values in the Levi itself.

Blueprint: unitary_shimura.root_split_maps
-/
theorem CartanRootData.complex_split_levi (x y : Dual ℝ X) :
    C.H₀ (x,y) = D x + Complex.I • D y := by
  apply e.faithful
  rw [C.complex_coordinates,map_add,map_smul,hD,hD]

include hE

/-- The Iwasawa sum in terms of the positive eigenspaces.

Blueprint: unitary_shimura.root_split_maps
-/
theorem CartanRootData.positive_sum {δ : Dual ℝ X}
    (hp : LinearMap.range i.toLinearMap = positivePart (E δ)) (V : g) :
    ∃ x y, ∃ Y ∈ positivePart (E δ), ∃ U, V = E x + Complex.I • E y + Y + P.embedding U := by
  obtain ⟨⟨x,y⟩,w,U,he⟩ := C.hb V
  refine ⟨x,y,i w,by rw [← hp];exact ⟨w,rfl⟩,U,?_⟩
  rw [he,C.complex_coordinates,hE,hD,hE,hD]

end Langlands.RealCoveringGroups.StandardIntegral
