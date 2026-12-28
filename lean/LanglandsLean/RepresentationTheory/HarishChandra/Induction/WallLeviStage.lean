import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallLevi
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallStage
import LanglandsLean.RepresentationTheory.HarishChandra.Families.InnerWallCharacter
import LanglandsLean.RepresentationTheory.HarishChandra.Families.OuterWallCharacter

/-! # Induction in stages from relative Levi geometry -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive CompactInduction.additive

variable {Ω K C g p q m : Type*} [Group K] [Group C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q] [LieRing m] [LieAlgebra ℂ m]
  [AddCommGroup Ω] [Module ℂ Ω]
  {P : HarishChandraPair K g} {M : HarishChandraPair C m} {e₀ : PairEmbedding M P}
  {U : Splitting e₀ p} {U' : Splitting e₀ q} {D : Ω →ₗ[ℂ] m} {α : Module.Dual ℂ Ω}

universe u

set_option maxHeartbeats 2500000 in
/-- The two characters are determined by the split family and the wall direction.

Blueprint: harish_chandra.wall_levi_stage
-/
theorem WallLevi.stage (F : WallLevi.{u} U U' D α)
    (h : IsSplitFamily e₀ D) (ν : LieCharacter ℂ m)
    (hν : ∀ k X, ν (M.adjoint k X) = ν X) (hν₀ : ∀ Z, ν (M.embedding Z) = 0) :
    Nonempty (WallStage.{u} U U' (gradingTwist h ν) α) := by
  rcases F with @⟨H,grp,l,ring,alg,red,Q,compactRed,e,n,a,ar,aa,A,b,br,ba,B,b',br',ba',
    B',he,hi,hi',W,ho,hs,hK,hθ⟩
  obtain ⟨μ,h₀,hl,hμ,hμ₀⟩ := W.inner_character ho ν hν hν₀ hs hθ
  obtain ⟨η,hη,hη₀,hval⟩ := W.outer_character ho h he hK
  have hc (z : Ω) (X : m) : gradingTwist h ν z X = η z (n.b X) + (μ ∘ α) z X := by
    rw [gradingTwist_apply,hval,Function.comp_apply,hl.value,h₀,he X]
    abel
  exact ⟨⟨H,l,Q,e,n,a,A,b,B,b',B',_,ho.smul (div_pos W.pos W.pos'),η,μ,hl,hη,hη₀,hμ,hμ₀,
    hi.stage ho hc,hi'.stage ho.symm hc⟩⟩

end Langlands.HarishChandra.Parabolic
