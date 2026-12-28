import LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericRegion
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularHead
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.StandardFiniteness

/-! # The regularity of the long operator in arbitrary dimension -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p p' l g : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing p'] [LieAlgebra ℂ p']
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {B : Splitting e p'}
  {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω] {ν : Ω → LieCharacter ℂ l} {a : l}


variable {E V : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ End ℂ E}
  {q : Representation.IntertwiningMap (ρ.comp e.i) τ}
  {σ δ : Ω → g →ₗ⁅ℂ⁆ End ℂ V}

  [HasCentralRadical ℂ g] {u : Ω}
  (L : IsGradingLine e a (fun t : ℂ ↦ ν (t • u))) (ho : Opposite A B a)
  (hν : ∀ Y, ∃ b : Dual ℂ Ω, ∀ z, ν z Y - ν 0 Y = b z)

include L ho hν

set_option maxHeartbeats 1850000 in
/-- At a point where the two extremal subquotients are identified
by the long operator, the entire space of parameters can be used.

Blueprint: harish_chandra.standard_value
-/
theorem IsCompactFamily.standard_value [HasCentralRadical ℂ l] [Module.Finite ℂ Ω]
    (h : IsCompactFamily P A.j A.r ν (fun _ ↦ d) σ q)
    (h' : IsCompactFamily P B.j B.r ν (fun _ ↦ d) δ q)
    (hτ : IsGKModule Q τ d) [(joint τ d).IsIrreducible] (ha : Q.group.FiniteMultiplicities τ)
    {x : Ω} (T : Hom ρ (σ x) ρ (δ x))
    (hk : IsGreatest {C : Subrepresentation (joint ρ (σ x)) | C ≠ ⊤} (T.ker _ _))
    (hi : IsLeast {C : Subrepresentation (joint ρ (δ x)) | C ≠ ⊥} (T.range _ _))
    (hl : ∀ F : Hom ρ (σ x) ρ (δ x), ∃! c : ℂ, F = c • T) :
    let R := Algebra.adjoin ℂ (Set.range (fun b : Dual ℂ Ω ↦ (b : Ω → ℂ)))
    ∃ S : Set Ω, IsGenericAlong u S ∧ IsRegularSpecialization R S x σ δ T := by
  have hs := IsCompactFamily.simple_region L ho hν h ho hτ ha
  have he := IsCompactFamily.opposite_region L ho hν h h' hτ ha
  have had := admissible_of_evaluation (L := P.group) e.i
    (regular_restriction e.i e.pull e.point) Q.reductive ha q.toLinearMap
    (q.isIntertwining _ _) h.separates
  refine ⟨_,hs.inter he,regular_head P.reductive (h.compatible x).1 had _ _ x σ δ
    (polynomial_action A.j A.r ν d σ h.compatible A.sum q.toLinearMap h.separates h.parabolic hν)
    (polynomial_action B.j B.r ν d δ h'.compatible B.sum q.toLinearMap h'.separates h'.parabolic hν)
    T hk hi hl ?_⟩
  intro z hz _
  have : (joint ρ (σ z)).IsIrreducible := hz.1
  obtain ⟨F,hF⟩ := hz.2
  exact ⟨F,(Representation.IsIrreducible.injective_or_eq_zero F).resolve_right hF⟩

end Langlands.HarishChandra.Parabolic
