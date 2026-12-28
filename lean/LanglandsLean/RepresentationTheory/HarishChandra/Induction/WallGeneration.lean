import LanglandsLean.RepresentationTheory.HarishChandra.Families.AffineSections
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.CompactChains
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.FiniteLengthTransfer
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.FiniteWall
import LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericChain
import LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericWall

/-! # Finite generation at each wall from the initial induction and its dual -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Relation
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive CompactInduction.additive

variable {H K l g E : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  [(joint τ d).IsIrreducible]
  {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω] [Module.Finite ℂ Ω]
  {ν : Ω → LieCharacter ℂ l} {o w : Ω}

variable {J ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {σ : J → Ω → g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {p : J → Type*} [∀ i, LieRing (p i)] [∀ i, LieAlgebra ℂ (p i)]
  {q : J → IntertwiningMap (ρ.comp e.i) τ} {C : J → Finset ι}
  {α : ι → Module.Dual ℂ Ω}

universe u₀

variable (s : J) (A : ∀ i, Splitting e (p i)) (hτ : IsGKModule Q τ d)

set_option quotPrecheck false
local notation "I" => (induction (A s).r (ν o) τ d P e.i (A s).j)
local notation "D₊" => (induction (A s).r (dualCharacter (ν o)) (dual τ) (dualLie hτ) P e.i (A s).j)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 4200000 in
/-- Finiteness at each intermediate Levi is a conclusion. Only the
canonical source and the induction from its contragredient data
are assumed finitely generated.

Blueprint: harish_chandra.wall_generation
-/
theorem wall_generation
    (hν : ∀ h Z, ν o (Q.adjoint h Z) = ν o Z) (hν₀ : ∀ Y, ν o (Q.embedding Y) = 0)
    (had : Q.group.FiniteMultiplicities τ)
    (hg : IsFinitelyGeneratedLieAction (I).differential)
    (hd : IsFinitelyGeneratedLieAction (D₊).differential)
    (hw : ∀ i, α i w = 1)
    (hp : ∀ i, ReflTransGen (fun i j ↦ C i ⊆ C j ∧ (C j \ C i).card = 1) s i)
    (haff : ∀ Y, ∃ f : Module.Dual ℂ Ω, ∀ z, ν z Y - ν 0 Y = f z)
    (h : ∀ i, IsCompactFamily P (A i).j (A i).r ν (fun _ ↦ d) (σ i) (q i))
    (hst : ∀ i j k, C i ⊆ C j → C j \ C i = {k} →
      Nonempty (WallStage.{u₀} (A i) (A j) ν (α k))) :
    (∀ i, IsFinitelyGeneratedLieAction (σ i o)) ∧
    (∀ i j k, C i ⊆ C j → C j \ C i = {k} →
      Nonempty (WallInduction.{u₀} (A i) (A j) ν τ d (α k) o)) := by
  have ha := admissible_of_evaluation (L := P.group) e.i
    (regular_restriction e.i e.pull e.point) Q.reductive had (q s).toLinearMap
    ((q s).isIntertwining _ _) (h s).separates
  obtain ⟨hn,hl⟩ := (h s).chains hτ o hν hν₀ had hg hd
  have hπ (i) := polynomial_sections (A i).j (A i).r ν d (σ i) (h i).compatible (A i).sum
    (q i).toLinearMap (h i).separates (h i).parabolic haff
  have hh (i) : IsGenericAlong w {z | Nonempty
      (Representation.Equiv (joint ρ (σ s z)) (joint ρ (σ i z)))} := by
    refine generic_chain (fun j z ↦ joint ρ (σ j z)) ?_ (hp i)
    rintro j k ⟨hjk,hc⟩
    obtain ⟨r,hr⟩ := Finset.card_eq_one.mp hc
    obtain ⟨F⟩ := hst j k r hjk hr
    exact F.generic (hw r) hτ had (h j) (h k)
  have hf (i) : IsFinitelyGeneratedLieAction (σ i o) :=
    finite_length_transfer ((h i).compatible o) ha ((hh i).dense o)
      (hπ s) (hπ i) (fun _ hz ↦ hz) hn hl
  refine ⟨hf,fun i j k hij hk ↦ ?_⟩
  obtain ⟨F⟩ := hst i j k hij hk
  exact F.at_finite_source hτ (h i) (hf i)

end Langlands.HarishChandra.Parabolic
