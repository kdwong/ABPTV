import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardGalleries
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.NonzeroContragredient
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.TransferLine
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.IsCompactFamily
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.StandardFiniteness
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactRestriction

/-! # Gallery products from a long morphism of the canonical inductions -/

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

local notation "O" => (induction (A t).r (ν o) τ d P e.i (A t).j)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

include hτ in
set_option maxHeartbeats 3550000 in
/-- The endpoint morphism on the canonical inductions determines
the regular long line in every compact realization.

Blueprint: harish_chandra.head_galleries
-/
theorem head_galleries
    (ho : Opposite (A s) (A t) a)
    (had : Q.group.FiniteMultiplicities τ)
    (T : IntertwiningMap (joint (I).compact (I).differential) (O).obj.ρ)
    (hn : T ≠ 0)
    (hk : IsGreatest {C : Subrepresentation (joint (I).compact (I).differential) | C ≠ ⊤} (T.ker _ _))
    (hi : IsLeast {C : Subrepresentation (O).obj.ρ | C ≠ ⊥} (T.range _ _))
    (hu : ∀ U : IntertwiningMap (joint (I).compact (I).differential) (O).obj.ρ, ∃! c : ℂ, U = c • T)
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
  have he : Nonempty (Representation.Equiv (joint ρ (σ s o))
      (joint (I).compact (I).differential)) := by
    rw [GK.joint_eq]
    obtain ⟨f,_⟩ := (h s).equiv (A s).sum o
    exact ⟨f⟩
  obtain ⟨f⟩ := he
  obtain ⟨g,_⟩ := (h t).equiv (A t).sum o
  let L := transport f.symm g.symm 1 T
  obtain ⟨hk',hi',_,hu'⟩ := transfer_line f.symm g.symm T hk hi hu L
    (transport_nonzero f.symm g.symm one_ne_zero hn)
  obtain ⟨D,hD⟩ := standard_galleries hτ had hα hw hp s t hs ht A ho hl haff hop
    h hst L hk' hi' hu'
  obtain ⟨hm,hn',hir,hs'⟩ := transfer_line f.symm g.symm T hk hi hu (D s t)
    (hD.regular _ _ (hs t)).1
  have ha := admissible_of_evaluation (L := P.group) e.i
    (regular_restriction e.i e.pull e.point) Q.reductive had (q s).toLinearMap
    ((q s).isIntertwining _ _) (h s).separates
  refine ⟨D,hD,hm,hn',hir,hs',harish_chandra_of_greatest ((h s).compatible o) ha _ hm,
    harish_chandra_range ((h s).compatible o) ha (ofActions ((h t).compatible o)) (D s t) hm,?_⟩
  intro Z _ _ π hirr f' hf
  exact equiv_range_of_simple_quotient (D s t) hm f' hf

end Langlands.HarishChandra.Parabolic
