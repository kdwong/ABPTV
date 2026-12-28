import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.MonoformTests
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.EvaluationCoinvariants

/-! # The minimal torsion criterion applied to algebraic induction -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

open Jacquet PairInduction
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {H K q l g E : Type*} [Group H] [Group K]
  [LieRing q] [LieAlgebra ℂ q]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  (A : Splitting e q)
  (ν : LieCharacter ℂ l) {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  (hτ : IsGKModule Q τ d)
  {a : l} {ω : ℂ}

set_option quotPrecheck false
local notation "I" => (induction A.r ν τ d P e.i A.j)
local notation "ε" => (compact_evaluation P e.i A.j A.r ν τ d)
local notation "χ" => (ν a + halfTrace A.r (A.t a) + ω)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

include hτ in
set_option maxHeartbeats 2600000 in
/-- Nonzero maps on submodules of the induction are injective.
Only the torsion functional estimate for a minimal nilradical is used.

Blueprint: harish_chandra.minimal_monoform
-/
theorem minimal_monoform [(joint τ d).IsIrreducible]
    {u : Type*} [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (hω : ∀ x, d a x = ω • x)
    (M : Set l) (hM : ∀ Y ∈ M, ∃ (Z : l) (c : ℂ), c ≠ 0 ∧ ⁅Z,Y⁆ = c • Y)
    (hz : power (d '' M) 1 ≠ ⊤)
    (i : u →ₗ⁅ℂ⁆ g)
    (hi : Submodule.span ℂ (Set.range i) =
      Submodule.span ℂ (A.positiveDirections a ∪ e.b '' M))
    (hg : IsFinitelyGeneratedLieAction ((I).differential.comp i))
    (ht : ∀ f ∈ torsion ((I).differential '' (A.positiveDirections a ∪ e.b '' M)),
      ∃ p : Polynomial ℂ, (∀ t : ℝ, 0 ≤ t → p.eval (χ - t) ≠ 0) ∧
      ∀ v, ε v = 0 → f (Polynomial.aeval ((I).differential (e.b a)) p v) = 0) :
    IsMonoform (I).obj.ρ := by
  let μ := (I).differential.comp i
  have he := A.evaluation_onto ν hτ hν hν₀
  have hn : Nontrivial E := by
    by_contra! hs
    exact hz (top_unique fun x _ ↦ by rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _)
  have := he.nontrivial
  have hp : power (Set.range μ) = power ((I).differential '' (A.positiveDirections a ∪ e.b '' M)) := by
    apply power_eq_of_span
    have hh := congrArg (Submodule.map (I).differential.toLinearMap) hi
    rw [Submodule.map_span,Submodule.map_span,← Set.range_comp] at hh
    exact hh
  have h₀ : (power (Set.range μ) 1).map (ε).toLinearMap ≠ ⊤ := by
    have h₁ := A.evaluation_inclusion (τ := τ) (d := d) ν M hM i hi
    exact fun h ↦ hz (top_unique (h ▸ Submodule.map_le_iff_le_comap.mpr h₁))
  have hχ (v : (I).obj) : (ε).toLinearMap ((I).differential (e.b a) v) =
      χ • (ε).toLinearMap v := by
    change ε ((I).differential (e.b a) v) = χ • ε v
    rw [← A.jt, compact_evaluation_lie]
    change d (A.r (A.t a)) (ε v) + (ν (A.r (A.t a)) + halfTrace A.r (A.t a)) • ε v = _
    rw [A.rt,hω,add_smul (ν a + _),add_comm]
  have := irreducible A.r ν τ d (fun x ↦ ⟨_,A.rt x⟩)
  refine monoform_of_tests (π := (I).obj.ρ) (q := (ε).toLinearMap)
    (evaluate_submodule P (inclusion e.i A.j) (joint τ (action A.r ν d)))
    μ hg ?_ ⟨FreeMonoid.of (.inr (e.b a)),rfl⟩ hχ h₀ ?_
  · rintro _ ⟨X,rfl⟩
    exact ⟨FreeMonoid.of (.inr (i X)),rfl⟩
  intro f hf
  apply ht f
  rw [mem_torsion] at hf ⊢
  rw [hp] at hf
  exact hf

end Langlands.HarishChandra.Parabolic
