import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.SymmetricOrbit
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.OppositeSpecialization

/-! # A single grading direction for all chambers -/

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


/-- An affine parameter line parallel to the Killing functional of a
grading element of a real symmetric pair. The stabilizer is tested
on all compact complex points.

Blueprint: harish_chandra.grading_line
-/
structure IsGradingLine (e : PairEmbedding Q P) (a : l) (ν : ℂ → LieCharacter ℂ l) : Prop where
  affine : ∀ Y, ∃ b : Dual ℂ ℂ, ∀ t, ν t Y - ν 0 Y = b t
  slope : ∀ Y, killingForm ℂ g (e.b a) (e.b Y) = ν 1 Y - ν 0 Y
  compact : ∀ Z, killingForm ℂ g (e.b a) (P.embedding Z) = 0
  stabilizer : ∀ k, (∀ X, killingForm ℂ g (e.b a) (P.adjoint k X) =
    killingForm ℂ g (e.b a) X) → ∃ h, k = e.i h
  symmetric : ∃ s : Submodule ℂ g, (∀ X, ∃ Z Y, Y ∈ s ∧ X = P.embedding Z + Y) ∧
    ∀ Y ∈ s, ∀ X ∈ s, ∃ Z, ⁅Y,X⁆ = P.embedding Z

variable {a : l} [HasCentralRadical ℂ g] (L : IsGradingLine e a ν) (ho : Opposite A B a)

include L ho

/-- The scalar orbit condition follows from the pair and its stabilizer.

Blueprint: harish_chandra.grading_line
-/
theorem IsGradingLine.coordinates (f) (hf : P.group.Regular f)
    (hi : ∀ h k, f (e.i h * k) = f k) :
    f ∈ Algebra.adjoin ℂ (Set.range (orbitCoordinate P (killingForm ℂ g (e.b a)))) := by
  obtain ⟨s,hs,hb⟩ := L.symmetric
  exact Orbit.symmetric_orbit P (e.b a) ho.semisimple L.compact s hs hb e.i L.stabilizer f hf hi

variable {E V : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ End ℂ E}
  {q : Representation.IntertwiningMap (ρ.comp e.i) τ}
  {σ δ : ℂ → g →ₗ⁅ℂ⁆ End ℂ V}

/-- The grading need not be positive for the chamber being considered.

Blueprint: harish_chandra.grading_line
-/
theorem IsCompactFamily.generic_chamber {r r' : Type*}
    [LieRing r] [LieAlgebra ℂ r] [LieRing r'] [LieAlgebra ℂ r']
    {C : Splitting e r} {D : Splitting e r'} {c : l}
    (h : IsCompactFamily P C.j C.r ν (fun _ ↦ d) σ q)
    (hc : Opposite C D c) (hτ : IsGKModule Q τ d)
    [(joint τ d).IsIrreducible] (ha : Q.group.FiniteMultiplicities τ) :
    {z | ¬(joint ρ (σ z)).IsIrreducible}.Countable := by
  have h₀ (Y : l) : ⁅e.b a,e.b Y⁆ = 0 := by rw [← e.b.map_lie,ho.central,map_zero]
  exact h.generic_semisimple L.affine (e.b a) hτ ha ho.semisimple h₀
    (hc.parameter (h₀ _) L.slope) L.compact (L.coordinates ho)

/-- At every finitely generated fibre there is a nonzero regular
specialization unique up to scalar. No sign condition on the value
of the parameter at the fibre is used.

Blueprint: harish_chandra.grading_line
-/
theorem IsCompactFamily.opposite_line [HasCentralRadical ℂ l]
    (h : IsCompactFamily P A.j A.r ν (fun _ ↦ d) σ q)
    (h' : IsCompactFamily P B.j B.r ν (fun _ ↦ d) δ q)
    (hτ : IsGKModule Q τ d) [(joint τ d).IsIrreducible] (ha : Q.group.FiniteMultiplicities τ)
    {x : ℂ} (hg : IsFinitelyGeneratedLieAction (σ x)) :
    ∃ T : Hom ρ (σ x) ρ (δ x), T ≠ 0 ∧
      ∀ U : Hom ρ (σ x) ρ (δ x), IsLineSpecialization x σ δ U ↔ ∃ c : ℂ, U = c • T :=
  h.opposite_specialization h' L.affine ho hτ ha hg L.slope L.compact (L.coordinates ho)

end Langlands.HarishChandra.Parabolic
