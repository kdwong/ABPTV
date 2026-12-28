import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.HeadGalleries
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.OppositeInduction
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.VanishingComparison

/-! # Products for standard modules from vanishing at the two ends -/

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
  {ν : Ω → LieCharacter ℂ l} {a : l} {o w : Ω}

variable {J ι V : Type*} [Finite ι] [Finite J] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {σ : J → Ω → g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {p : J → Type*} [∀ i, LieRing (p i)] [∀ i, LieAlgebra ℂ (p i)]
  {q : J → IntertwiningMap (ρ.comp e.i) τ} {C : J → Finset ι}
  {α : ι → Module.Dual ℂ Ω}

variable (s t : J) (A : ∀ i, Splitting e (p i)) (hτ : IsGKModule Q τ d)

set_option quotPrecheck false
local notation "I" => (induction (A s).r (ν o) τ d P e.i (A s).j)
local notation "D₊" => (induction (A s).r (dualCharacter (ν o)) (dual τ) (dualLie hτ) P e.i (A s).j)

local notation "O" => (induction (A t).r (ν o) τ d P e.i (A t).j)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "D₋" => (induction (A t).r (dualCharacter (ν o)) (dual τ) (dualLie hτ) P e.i (A t).j)

set_option maxHeartbeats 5300000 in
/-- Nonzero regular products and the long line follow from vanishing
on the two extreme modules and parabolic induction in stages.

Blueprint: harish_chandra.vanishing_galleries
-/
theorem vanishing_galleries
    (ho : Opposite (A s) (A t) a)
    (hν : ∀ h Z, ν o (Q.adjoint h Z) = ν o Z) (hν₀ : ∀ U, ν o (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ)
    (hpos : ∀ C : Subrepresentation (joint (I).compact (I).differential), C ≠ ⊤ →
      ∀ U : IntertwiningMap C.toRepresentation (O).obj.ρ, U = 0)
    (hneg : ∀ C : Subrepresentation (joint (D₋).compact (D₋).differential), C ≠ ⊤ →
      ∀ U : IntertwiningMap C.toRepresentation (D₊).obj.ρ, U = 0)
    (hg : IsFinitelyGeneratedLieAction (I).differential)
    (hα : Function.Injective α) (hw : ∀ i, α i w = 1)
    (hp : ∀ i j, C i ⊆ C j →
      ReflTransGen (fun i j ↦ C i ⊆ C j ∧ (C j \ C i).card = 1) i j)
    (hs : ∀ i, C s ⊆ C i) (ht : ∀ i, C i ⊆ C t)
    (hl : IsGradingLine e a (fun t : ℂ ↦ ν (t • w)))
    (haff : ∀ Y, ∃ f : Module.Dual ℂ Ω, ∀ z, ν z Y - ν 0 Y = f z)
    (hop : ∀ i, ∃ j c, Opposite (A i) (A j) c)
    (h : ∀ i, IsCompactFamily P (A i).j (A i).r ν (fun _ ↦ d) (σ i) (q i))
    (hst : ∀ i j k, C i ⊆ C j → C j \ C i = {k} →
      Nonempty (WallInduction (A i) (A j) ν τ d (α k) o)) :
    ∃ D, IsStandardSystem ρ σ C w o D ∧
      let T := D s t
      IsGreatest {S : Subrepresentation (joint ρ (σ s o)) | S ≠ ⊤} (T.ker _ _) ∧
      IsLeast {S : Subrepresentation (joint ρ (σ t o)) | S ≠ ⊥} (T.range _ _) ∧
      (T.range _ _).toRepresentation.IsIrreducible ∧
      (∀ U : Hom ρ (σ s o) ρ (σ t o), ∃! z : ℂ, U = z • T) ∧
      IsHarishChandraModule P ρ (σ s o) ∧
      harishChandra P (GK.submodule (X := ofActions ((h t).compatible o)) (T.range _ _)) ∧
      ∀ {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
        (π : Representation ℂ (FreeMonoid (K ⊕ g)) Z), π.IsIrreducible →
        ∀ f : IntertwiningMap (joint ρ (σ s o)) π, Function.Surjective f →
          ∃! α : Representation.Equiv π (T.range _ _).toRepresentation,
            ∀ v, (α (f v)).val = T v := by
  obtain ⟨T,hn⟩ := opposite_induction (A s) (A t) (ν o) hτ ho hν hν₀ had
    hl.compact hl.stabilizer hl.symmetric hg
  obtain ⟨hk,hi,hu⟩ :=
    vanishing_comparison (A s) (A t) (ν o) hτ hν hν₀ had hpos hneg T hn
  exact head_galleries s t A hτ ho had T hn hk hi hu hα hw hp hs ht hl haff hop h hst

end Langlands.HarishChandra.Parabolic
