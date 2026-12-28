import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.GalleryFactorization
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.WallInduction
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardValue

/-! # Standard operators by factorization through adjacent Levi subgroups -/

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

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 2400000 in
/-- Parabolic data on adjacent intervals, and the simple head and
socle conditions at the two extremes, imply factorization.

Blueprint: harish_chandra.standard_galleries
-/
theorem standard_galleries
    (hτ : IsGKModule Q τ d) (had : Q.group.FiniteMultiplicities τ)
    (hα : Function.Injective α) (hw : ∀ i, α i w = 1)
    (hp : ∀ i j, C i ⊆ C j →
      ReflTransGen (fun i j ↦ C i ⊆ C j ∧ (C j \ C i).card = 1) i j)
    (s t : J) (hs : ∀ i, C s ⊆ C i) (ht : ∀ i, C i ⊆ C t)
    (A : ∀ i, Splitting e (p i)) (ho : Opposite (A s) (A t) a)
    (hl : IsGradingLine e a (fun t : ℂ ↦ ν (t • w)))
    (haff : ∀ Y, ∃ f : Module.Dual ℂ Ω, ∀ z, ν z Y - ν 0 Y = f z)
    (hop : ∀ i, ∃ j c, Opposite (A i) (A j) c)
    (h : ∀ i, IsCompactFamily P (A i).j (A i).r ν (fun _ ↦ d) (σ i) (q i))
    (hst : ∀ i j k, C i ⊆ C j → C j \ C i = {k} →
      Nonempty (WallInduction (A i) (A j) ν τ d (α k) o))
    (L : Hom ρ (σ s o) ρ (σ t o))
    (hk : IsGreatest {C : Subrepresentation (joint ρ (σ s o)) | C ≠ ⊤} (L.ker _ _))
    (hi : IsLeast {C : Subrepresentation (joint ρ (σ t o)) | C ≠ ⊥} (L.range _ _))
    (hu : ∀ F : Hom ρ (σ s o) ρ (σ t o), ∃! c : ℂ, F = c • L) :
    ∃ D, IsStandardSystem ρ σ C w o D := by
  have ha := admissible_of_evaluation (L := P.group) e.i
    (regular_restriction e.i e.pull e.point) Q.reductive had (q s).toLinearMap
    ((q s).isIntertwining _ _) (h s).separates
  have hg (i) : IsGenericAlong w {z | (joint ρ (σ i z)).IsIrreducible} := by
    obtain ⟨j,c,hc⟩ := hop i
    exact IsCompactFamily.simple_region hl ho haff (h i) hc hτ had
  have hπ (i) := polynomial_action (A i).j (A i).r ν d (σ i) (h i).compatible (A i).sum
    (q i).toLinearMap (h i).separates (h i).parabolic haff
  refine gallery_factorization P.reductive ((h s).compatible o).1 ha
    ((h s).countable hτ o) hα hw hg hp ?_ s t hs ht (hπ s) (hπ t) L hk hi hu
  intro i j hij h₁
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp h₁
  obtain ⟨F⟩ := hst i j k hij hk
  rw [hk]
  exact F.gallery (hw k) hτ had (h i) (h j)

end Langlands.HarishChandra.Parabolic
