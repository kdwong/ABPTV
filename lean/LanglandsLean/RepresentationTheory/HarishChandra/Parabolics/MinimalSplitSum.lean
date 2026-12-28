import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberCoordinates
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitCartan
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradingStabilizer

/-! # The minimal sum for either sign of the split embedding -/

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

variable (C : CartanPresentation b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {I : Type*} [Fintype I] {Z : I → P.group.Lie} {S : SplitCartan P b Z}

set_option maxHeartbeats 1200000 in
/-- The minimal sum only requires inclusion of the real split directions.

Blueprint: unitary_shimura.minimal_split_sum
-/
theorem CartanPresentation.minimal_split_sum {L : Dual ℝ X → g} {D : Set g}
    (hi : Submodule.span ℂ (Set.range i) = Submodule.span ℂ D)
    (hA : ∀ y, e.b (C.H₀ (y,0)) ∈ Submodule.span ℂ (Set.range L)) :
    Submodule.span ℂ D ⊔ Submodule.span ℂ (Set.range L) ⊔
      LinearMap.range P.embedding.toLinearMap = ⊤ := by
  refine top_unique fun V _ ↦ ?_
  obtain ⟨⟨y,z⟩,W,U,h⟩ := C.hb V
  have hs : e.b (C.H₀ (y,z)) = e.b (C.H₀ (y,0)) + Complex.I • e.b (C.H₀ (z,0)) := by
    rw [← C.hZ,← C.hZ,← C.hZ,C.coordinates.2.2.1]
    change C.j ((C.Z (y,0)).val + Complex.I • (C.Z (z,0)).val) = _
    rw [map_add,map_smul]
  rw [h,hs,add_comm (_ + _) (i W)]
  refine Submodule.mem_sup.mpr ⟨_,?_,_,⟨U,rfl⟩,rfl⟩
  refine Submodule.mem_sup.mpr ⟨_,?_,_,Submodule.add_mem _ (hA y)
    (Submodule.smul_mem _ _ (hA z)),rfl⟩
  rw [← hi]
  exact Submodule.subset_span ⟨W,rfl⟩

/-- The split directions in the semisimple refinement belong to the derived ideal.

Blueprint: unitary_shimura.minimal_split_sum
-/
theorem CartanPresentation.split_in_derived (hA : ∀ y, S.A y = e.b (C.H₀ (y,0)))
    (x : Dual ℝ X) : S.A x ∈ derivedSeries ℂ g 1 := by
  rw [hA,← C.hZ]
  exact Osborne.semisimple_image C.j _

end

variable (C : CartanChamber.{w₀} b J A a i N)
include C

variable {I : Type*} [Fintype I] {Z : I → P.group.Lie} {S : SplitCartan P b Z}

/-- The same conclusion for a chamber equipped with its minimal walls.

Blueprint: unitary_shimura.minimal_split_sum
-/
theorem CartanChamber.minimal_split_sum {L : Dual ℝ X → g} {D : Set g}
    (hi : Submodule.span ℂ (Set.range i) = Submodule.span ℂ D)
    (hA : ∀ y, e.b (C.H₀ (y,0)) ∈ Submodule.span ℂ (Set.range L)) :
    Submodule.span ℂ D ⊔ Submodule.span ℂ (Set.range L) ⊔
      LinearMap.range P.embedding.toLinearMap = ⊤ :=
  C.toCartanPresentation.minimal_split_sum hi hA

/-- The same conclusion for a chamber equipped with its minimal walls.

Blueprint: unitary_shimura.minimal_split_sum
-/
theorem CartanChamber.split_in_derived (hA : ∀ y, S.A y = e.b (C.H₀ (y,0)))
    (x : Dual ℝ X) : S.A x ∈ derivedSeries ℂ g 1 :=
  C.toCartanPresentation.split_in_derived hA x

end Langlands.RealCoveringGroups.StandardIntegral
