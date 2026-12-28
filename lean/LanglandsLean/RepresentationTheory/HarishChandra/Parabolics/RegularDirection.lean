import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicSplitting
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.NormalizedInduction

/-! # Directions with stabilizer equal to the common Levi -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p p' l g : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing p'] [LieAlgebra ℂ p']
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  (A : Splitting e p) (B : Splitting e p')
  (ν : ℂ → LieCharacter ℂ l) (η : Dual ℂ g)

/-- Inclusion of the nilradical in the ambient Lie algebra.

Blueprint: harish_chandra.regular_direction
-/
abbrev Splitting.radicalMap : B.r.ker →ₗ⁅ℂ⁆ g := B.j.comp B.r.ker.incl

/-- The radical is finite dimensional.

Blueprint: harish_chandra.regular_direction
-/
theorem Splitting.radical_finite : Module.Finite ℂ B.r.ker := by
  have := P.finite
  exact Module.Finite.of_injective B.radicalMap.toLinearMap
    (fun _ _ h ↦ Subtype.ext (B.injective h))

/-- A linear choice of compact part for the infinitesimal Iwasawa sum.

Blueprint: harish_chandra.regular_direction
-/
theorem Splitting.compact_part :
    ∃ c : g →ₗ[ℂ] P.group.Lie, ∀ X, ∃ Y, X = A.j Y + P.embedding (c X) := by
  let F := A.j.toLinearMap.coprod P.embedding.toLinearMap
  have hs : Function.Surjective F := by
    intro X
    obtain ⟨Y,Z,h⟩ := A.sum X
    exact ⟨(Y,Z),h.symm⟩
  obtain ⟨d,hd⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  exact ⟨(LinearMap.snd ℂ _ _).comp d,fun X ↦ ⟨(d X).1,(LinearMap.congr_fun hd X).symm⟩⟩

/-- The direction of the affine parameter on both parabolics,
with coadjoint stabilizer contained in the Levi.

Blueprint: harish_chandra.regular_direction
-/
structure IsRegularDirection : Prop where
  source : ∀ Y, η (A.j Y) = ν 1 (A.r Y) - ν 0 (A.r Y)
  target : ∀ Y, η (B.j Y) = ν 1 (B.r Y) - ν 0 (B.r Y)
  compact : ∀ Z, η (P.embedding Z) = 0
  regular : ∀ Y, (∀ X, η ⁅Y,X⁆ = 0) → ∃ Z, Y = e.b Z

variable {A B ν η} (h : IsRegularDirection A B ν η)

include h

/-- The alternating form of the direction is zero on either parabolic.

Blueprint: harish_chandra.regular_direction
-/
theorem IsRegularDirection.bracket :
    (∀ X Y, η ⁅A.j X,A.j Y⁆ = 0) ∧ ∀ X Y, η ⁅B.j X,B.j Y⁆ = 0 := by
  constructor
  · intro X Y
    rw [← A.j.map_lie,h.source,A.r.map_lie,lieCharacter_apply_lie,lieCharacter_apply_lie,sub_zero]
  · intro X Y
    rw [← B.j.map_lie,h.target,B.r.map_lie,lieCharacter_apply_lie,lieCharacter_apply_lie,sub_zero]

/-- The second radical is killed by the direction.

Blueprint: harish_chandra.regular_direction
-/
theorem IsRegularDirection.radical (X : B.r.ker) : η (B.radicalMap X) = 0 := by
  change η (B.j X.val) = 0
  rw [h.target,LieHom.mem_ker.mp X.property,map_zero,map_zero,sub_zero]

end Langlands.HarishChandra.Parabolic
