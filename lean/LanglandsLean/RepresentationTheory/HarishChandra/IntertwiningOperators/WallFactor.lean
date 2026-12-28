import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.InducedAtWall
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.InducedLineValue
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.FiniteInducing

/-! # A normalized adjacent operator is induced in stages -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive CompactInduction.additive

variable {Ω K C g p q m E : Type*} [Group K] [Group C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q] [LieRing m] [LieAlgebra ℂ m]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup Ω] [Module ℂ Ω]
  {P : HarishChandraPair K g} {M : HarishChandraPair C m} {e₀ : PairEmbedding M P}
  {U : Splitting e₀ p} {U' : Splitting e₀ q} {ν : Ω → LieCharacter ℂ m}
  {τ : Representation ℂ C E} {d : m →ₗ⁅ℂ⁆ Module.End ℂ E}

variable [HasCentralRadical ℂ m] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ M.group.Lie]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  {κ : Representation ℂ K V} {σ δ : Ω → g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {v v' : IntertwiningMap (κ.comp e₀.i) τ}
  {ι : Type*} {α : ι → Module.Dual ℂ Ω} {i : ι} {x w : Ω}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 3600000 in
/-- A regular value spanning the adjacent line is induced from a unique normalized
inner value for the two evaluations in stages.

Blueprint: harish_chandra.wall_factor
-/
theorem WallStage.factor [(joint τ d).IsIrreducible]
    (F : WallStage U U' ν (α i)) (hw : ∀ j, α j w = 1)
    (hτ : IsGKModule M τ d) (had : M.group.FiniteMultiplicities τ)
    (h : IsCompactFamily P U.j U.r ν (fun _ ↦ d) σ v)
    (h' : IsCompactFamily P U'.j U'.r ν (fun _ ↦ d) δ v')
    (hg : IsFinitelyGeneratedLieAction (σ x)) {T : Hom κ (σ x) κ (δ x)}
    (ht : ∀ V : Hom κ (σ x) κ (δ x), IsRegularAlong w x σ δ V → ∃! c : ℂ, V = c • T) :
    F.Induces d σ δ v v' x T := by
  rcases F with @⟨H,grp,l,ring,alg,red,Q,compactRed,e,n,a,ar,aa,A,b,br,ba,B,b',br',ba',
    B',c,ho,η,μ,hl,hη,hη₀,hμ,hμ₀,h₀,h₁⟩
  obtain ⟨ρ,hρ⟩ := B.exists_compact_family μ (fun _ ↦ d) (fun _ ↦ hτ) hμ hμ₀
  obtain ⟨γ,hγ⟩ := B'.exists_compact_family μ (fun _ ↦ d) (fun _ ↦ hτ) hμ hμ₀
  obtain ⟨r,hr,he⟩ := h₀.compact h (hρ.pullback (α i)) hη hη₀ x
  obtain ⟨s,hs,he'⟩ := h₁.compact h' (hγ.pullback (α i)) hη hη₀ x
  have hg₀ := hr.finite_inducing x (hρ.compatible (α i x)) hg
  obtain ⟨S,hn,hS⟩ := IsCompactFamily.opposite_line hl ho hρ hγ hτ had hg₀
  have hi := IsCompactFamily.generic_chamber hl ho hρ ho hτ had
  have ha := admissible_of_evaluation (L := P.group) e₀.i
    (regular_restriction e₀.i e₀.pull e₀.point) M.reductive had v.toLinearMap
    (v.isIntertwining _ _) h.separates
  exact ⟨ρ,γ,hρ,hγ,r,s,hr,hs,he,he',induced_line_value i hw hr hs ha
    (hρ.compatible (α i x)) hi hn ((hS S).mpr ⟨1,(one_smul _ _).symm⟩) ht⟩

end Langlands.HarishChandra.Parabolic
