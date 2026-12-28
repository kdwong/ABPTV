import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardGalleries
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.OppositeInduction
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.CompactOrdinary

/-! # Products for standard modules from ordinary exponents at the two ends -/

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

open Jacquet

variable (s t : J) (A : ∀ i, Splitting e (p i)) (hτ : IsGKModule Q τ d) {ω : ℂ}

set_option quotPrecheck false
local notation "I" => (induction (A s).r (ν o) τ d P e.i (A s).j)
local notation "D₊" => (induction (A s).r (dualCharacter (ν o)) (dual τ) (dualLie hτ) P e.i (A s).j)
local notation "ε" => (compact_evaluation P e.i (A s).j (A s).r (dualCharacter (ν o)) (dual τ) (dualLie hτ))
local notation "χ" => (halfTrace (A s).r ((A s).t a) - (ν o) a - ω)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "D₋" => (induction (A t).r (dualCharacter (ν o)) (dual τ) (dualLie hτ) P e.i (A t).j)
local notation "D₂" =>
  (induction (A t).r (dualCharacter (dualCharacter (ν o))) (dual (dual τ))
    (dualLie (contragredient hτ)) P e.i (A t).j)
local notation "ε₂" =>
  (compact_evaluation P e.i (A t).j (A t).r (dualCharacter (dualCharacter (ν o)))
    (dual (dual τ)) (dualLie (contragredient hτ)))
local notation "χ₂" => (halfTrace (A t).r ((A t).t (-a)) - dualCharacter (ν o) (-a) - ω)

set_option maxHeartbeats 5000000 in
/-- No exponent condition at an intermediate chamber or choice
of an intertwining operator enters the hypotheses.

Blueprint: harish_chandra.ordinary_galleries
-/
theorem ordinary_galleries
    (ho : Opposite (A s) (A t) a)
    (hν : ∀ h Z, ν o (Q.adjoint h Z) = ν o Z) (hν₀ : ∀ U, ν o (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ) (hω : ∀ x, d a x = ω • x)
    (hb : ExcludesRay ((D₊).differential (e.b a)) ((D₊).differential '' (A s).positiveDirections a)
      χ (LinearMap.ker (ε).toLinearMap))
    (he₁ : OppositeExponents (I).compatible ((A t).positiveDirections (-a))
      ((A s).positiveDirections a) (e.b a) χ)
    (hb₂ : ExcludesRay ((D₂).differential (e.b (-a)))
      ((D₂).differential '' (A t).positiveDirections (-a)) χ₂ (LinearMap.ker (ε₂).toLinearMap))
    (he₂ : OppositeExponents (D₋).compatible ((A s).positiveDirections (- -a))
      ((A t).positiveDirections (-a)) (e.b (-a)) χ₂)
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
  have he : Nonempty (Representation.Equiv (joint ρ (σ s o))
      (joint (I).compact (I).differential)) := by
    rw [GK.joint_eq]
    obtain ⟨f,_⟩ := (h s).equiv (A s).sum o
    exact ⟨f⟩
  obtain ⟨f⟩ := he
  obtain ⟨g,_⟩ := (h t).equiv (A t).sum o
  let L := transport f.symm g.symm 1 T
  obtain ⟨hk,hi,_,hu,_⟩ := compact_ordinary.{_,_,_,_,_,_,_,_,_,_,0} (A s) (A t) hτ ho hν hν₀ had hω
    hb he₁ hb₂ he₂ (h s) (h t) L (transport_nonzero f.symm g.symm one_ne_zero hn)
  obtain ⟨D,hD⟩ := standard_galleries hτ had hα hw hp s t hs ht A ho hl haff hop
    h hst L hk hi hu
  exact ⟨D,hD,compact_ordinary (A s) (A t) hτ ho hν hν₀ had hω hb he₁ hb₂ he₂
    (h s) (h t) (D s t) (hD.regular _ _ (hs t)).1⟩

end Langlands.HarishChandra.Parabolic
