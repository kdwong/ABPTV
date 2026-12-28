import LanglandsLean.RepresentationTheory.HarishChandra.Induction.WallInduction
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.FiniteInducing

/-! # A finitely generated direct induction supplies the inner finiteness at a wall -/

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
  {κ : Representation ℂ K V} {σ : Ω → g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {v : IntertwiningMap (κ.comp e₀.i) τ}
  {L : Module.Dual ℂ Ω} {x : Ω}

universe u₀

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2450000 in
/-- The geometric induction in stages identities imply the wall hypothesis
as soon as the direct source is finitely generated at the parameter.

Blueprint: harish_chandra.finite_wall
-/
theorem WallStage.at_finite_source (F : WallStage.{u₀} U U' ν L)
    (hτ : IsGKModule M τ d) (h : IsCompactFamily P U.j U.r ν (fun _ ↦ d) σ v)
    (hg : IsFinitelyGeneratedLieAction (σ x)) : Nonempty (WallInduction.{u₀} U U' ν τ d L x) := by
  refine ⟨⟨F,?_⟩⟩
  rcases F with @⟨H,grp,l,ring,alg,red,Q,compactRed,e,n,a,ar,aa,A,b,br,ba,B,b',br',ba',
    B',c,ho,η,μ,hl,hη,hη₀,hμ,hμ₀,h₀,h₁⟩
  obtain ⟨ρ,hρ⟩ := B.exists_compact_family μ (fun _ ↦ d) (fun _ ↦ hτ) hμ hμ₀
  obtain ⟨r,hr,_⟩ := h₀.compact h (hρ.pullback L) hη hη₀ x
  have hu : Nonempty (Representation.Equiv
      (joint (CompactInduction.space Q.group n.i τ).toRepresentation (ρ (L x)))
      (joint (induction B.r (μ (L x)) τ d Q n.i B.j).compact
        (induction B.r (μ (L x)) τ d Q n.i B.j).differential)) := by
    obtain ⟨u,_⟩ := hρ.equiv B.sum (L x)
    rw [GK.joint_eq]
    exact ⟨u⟩
  obtain ⟨u⟩ := hu
  exact finite_generation_equiv u (hr.finite_inducing x (hρ.compatible (L x)) hg)

end Langlands.HarishChandra.Parabolic
