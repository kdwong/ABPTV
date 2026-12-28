import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.PermutedDiagonal
import Mathlib.Data.Matrix.Block

/-! # Direct sums of covariant matrices -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Osborne

variable {K g ι J : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {P : HarishChandraPair K g}

set_option maxHeartbeats 1150000 in
/-- Direct sums preserve both covariance conditions.

Blueprint: harish_chandra.covariant_blocks
-/
theorem IsCovariant.blocks {A : Matrix ι ι g} {B : Matrix J J g}
    (hA : IsCovariant P A) (hB : IsCovariant P B) :
    IsCovariant P (fromBlocks A 0 0 B) := by
  constructor
  · intro k
    obtain ⟨U,V,hu,hv,he⟩ := hA.compact k
    obtain ⟨T,D,ht,hd,hf⟩ := hB.compact k
    refine ⟨fromBlocks U 0 0 T,fromBlocks V 0 0 D,?_,?_,?_⟩
    · simp [fromBlocks_multiply,hu,ht,fromBlocks_one]
    · simp [fromBlocks_multiply,hv,hd,fromBlocks_one]
    rintro (i | i) (j | j) <;> simp [Fintype.sum_sum_type,he,hf]
  intro X
  obtain ⟨U,hu⟩ := hA.lie X
  obtain ⟨T,ht⟩ := hB.lie X
  refine ⟨fromBlocks U 0 0 T,?_⟩
  rintro (i | i) (j | j) <;> simp [Fintype.sum_sum_type,hu,ht]

/-- Each compact-fixed central direction can be added on the diagonal.

Blueprint: harish_chandra.covariant_blocks
-/
theorem covariant_diagonal (Z : ι → g)
    (hc : ∀ j, Z j ∈ center ℂ g) (hk : ∀ k j, P.adjoint k (Z j) = Z j) :
    IsCovariant P (diagonal Z) :=
  covariant_permuted Z hc (fun k ↦ ⟨Equiv.refl _,hk k⟩)

end Langlands.HarishChandra.Osborne
