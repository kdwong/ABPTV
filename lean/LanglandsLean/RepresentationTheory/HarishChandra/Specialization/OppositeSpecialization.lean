import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.GenericOpposite
import LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericSemisimple
import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.KillingDirection
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.FamilySpecialization
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.LineValue

/-! # The line of opposite standard operators -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p p' l g : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing p'] [LieAlgebra ℂ p']
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {B : Splitting e p'}
  {ν : ℂ → LieCharacter ℂ l} {η : Dual ℂ g}

  {E V : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ End ℂ E}
  {q : Representation.IntertwiningMap (ρ.comp e.i) τ}
  {σ : ℂ → g →ₗ⁅ℂ⁆ End ℂ V}
  {δ : ℂ → g →ₗ⁅ℂ⁆ End ℂ V} {a : l}
  (h : IsCompactFamily P A.j A.r ν (fun _ ↦ d) σ q)
  (h' : IsCompactFamily P B.j B.r ν (fun _ ↦ d) δ q)
  (hν : ∀ Y, ∃ b : Dual ℂ ℂ, ∀ t, ν t Y - ν 0 Y = b t)

include h h' hν

set_option maxHeartbeats 950000 in
/-- Specialization at every parameter of an affine family of opposite inductions.
Only the line of specializations is asserted to be unique at a singular parameter.

Blueprint: harish_chandra.opposite_specialization
-/
theorem IsCompactFamily.opposite_specialization [HasCentralRadical ℂ g] [HasCentralRadical ℂ l]
    (ho : Opposite A B a) (hτ : IsGKModule Q τ d)
    [(joint τ d).IsIrreducible] (ha : Q.group.FiniteMultiplicities τ) {x : ℂ}
    (hg : IsFinitelyGeneratedLieAction (σ x))
    (hl : ∀ X, killingForm ℂ g (e.b a) (e.b X) = ν 1 X - ν 0 X)
    (hk : ∀ Z, killingForm ℂ g (e.b a) (P.embedding Z) = 0)
    (hm : ∀ f, P.group.Regular f → (∀ b k, f (e.i b * k) = f k) →
      f ∈ Algebra.adjoin ℂ (Set.range (orbitCoordinate P (killingForm ℂ g (e.b a))))) :
    ∃ T : Hom ρ (σ x) ρ (δ x), T ≠ 0 ∧
      ∀ U : Hom ρ (σ x) ρ (δ x), IsLineSpecialization x σ δ U ↔ ∃ c : ℂ, U = c • T := by
  have : Nontrivial E := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ (FreeMonoid (H ⊕ l))) (joint τ d).asModule
  have hi := regular_restriction e.i e.pull e.point
  have had := admissible_of_evaluation (L := P.group) e.i hi Q.reductive ha
    q.toLinearMap (q.isIntertwining _ _) h.separates
  have hη := ho.killing_direction hl hk
  have hc : ∀ Y, ⁅e.b a,e.b Y⁆ = 0 := fun Y ↦ by rw [← e.b.map_lie,ho.central,map_zero]
  have hs := h.generic_semisimple hν (e.b a) hτ ha ho.semisimple hc hη.source hk hm
  have hd := h'.generic_semisimple hν (e.b a) hτ ha ho.semisimple hc hη.target hk hm
  obtain ⟨S,hS,hT⟩ := h.generic_opposite h' hν ho hη hτ ha hg
  have he := (hS.union hs).insert x
  obtain ⟨T,hn,hU⟩ := h.specialize h' ha hν (complement_infinite he)
    (fun hx ↦ hx (Set.mem_insert _ _)) hg
    (fun _ hz ↦ Classical.byContradiction fun ht ↦ hz (.inr (.inr ht)))
    (fun z hz ↦ hT z (fun ht ↦ hz (.inr (.inl ht))))
  have hu : IsLineSpecialization x σ δ T := ⟨_,he,hU⟩
  refine ⟨T,hn,fun U ↦ ⟨fun ht ↦ ?_,?_⟩⟩
  · exact IsLineSpecialization.proportional P.reductive (h.compatible x).1 had hs hd ht hu hn
  · rintro ⟨c,rfl⟩
    exact hu.smul c

end Langlands.HarishChandra.Parabolic
