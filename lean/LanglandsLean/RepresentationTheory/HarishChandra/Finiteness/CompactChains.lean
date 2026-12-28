import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.JointChains
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.FiniteGenerationEquiv
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.ComparisonInduction
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallStage

/-! # Finite length in a compact realization of induction -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra

/-- The descending chain condition transfers along an equivalence.

Blueprint: harish_chandra.compact_chains
-/
theorem artinian_of_equiv {V W M : Type*} [Monoid M] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ M V} {τ : Representation ℂ M W}
    (e : Representation.Equiv π τ)
    (h : WellFounded ((· < ·) : Subrepresentation τ → _ → Prop)) :
    WellFounded ((· < ·) : Subrepresentation π → _ → Prop) := by
  let F (U : Subrepresentation π) : Subrepresentation τ :=
    ⟨U.toSubmodule.map e.toLinearMap,fun m _ hx ↦ by
      obtain ⟨v,hv,rfl⟩ := hx
      exact ⟨_,U.apply_mem_toSubmodule m hv,e.isIntertwining _ _ m v⟩⟩
  refine Subrelation.wf (fun {B C} hbc ↦ show F B < F C from ?_) (InvImage.wf F h)
  refine ⟨Submodule.map_mono hbc.le,fun hh ↦ hbc.not_ge fun v hv ↦ ?_⟩
  obtain ⟨w,hw,he⟩ := hh (show e v ∈ F C from ⟨v,hv,rfl⟩)
  exact e.injective he ▸ hw

namespace Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {H K q l g E : Type*} [Group H] [Group K]
  [LieRing q] [LieAlgebra ℂ q]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  {A : Splitting e q} {Ω V : Type*} [AddCommGroup V] [Module ℂ V]
  {ν : Ω → LieCharacter ℂ l} {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  {ρ : Representation ℂ K V} {σ : Ω → g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {v : IntertwiningMap (ρ.comp e.i) τ} (hτ : IsGKModule Q τ d) (x : Ω)

set_option quotPrecheck false
local notation "I" => (induction A.r (ν x) τ d P e.i A.j)
local notation "D₊" => (induction A.r (dualCharacter (ν x)) (dual τ) (dualLie hτ) P e.i A.j)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2000000 in
/-- Finite generation of the canonical induction and its canonical
contragredient induction gives both chain conditions on the compact space.

Blueprint: harish_chandra.compact_chains
-/
theorem IsCompactFamily.chains (h : IsCompactFamily P A.j A.r ν (fun _ ↦ d) σ v)
    (hν : ∀ h Z, ν x (Q.adjoint h Z) = ν x Z) (hν₀ : ∀ Y, ν x (Q.embedding Y) = 0)
    (had : Q.group.FiniteMultiplicities τ)
    (hg : IsFinitelyGeneratedLieAction (I).differential)
    (hd : IsFinitelyGeneratedLieAction (D₊).differential) :
    WellFounded ((· > ·) : Subrepresentation (joint ρ (σ x)) → _ → Prop) ∧
      WellFounded ((· < ·) : Subrepresentation (joint ρ (σ x)) → _ → Prop) := by
  have := P.finite
  have he : Nonempty (Representation.Equiv (joint ρ (σ x)) (joint (I).compact (I).differential)) := by
    rw [GK.joint_eq]
    obtain ⟨u,_⟩ := h.equiv A.sum x
    exact ⟨u⟩
  have hf : Nonempty (Representation.Equiv (joint (D₊).compact (D₊).differential)
      (joint (dual (I).compact) (dualLie (I).compatible))) := by
    rw [GK.joint_eq D₊]
    exact A.dual_equiv (ν x) hτ hν hν₀ had
  obtain ⟨u⟩ := he
  obtain ⟨a⟩ := hf
  exact ⟨joint_noetherian ρ (finite_generation_equiv u.symm hg),
    artinian_of_equiv u (joint_artinian (I).compatible (finite_generation_equiv a hd))⟩

end Parabolic

end Langlands.HarishChandra
