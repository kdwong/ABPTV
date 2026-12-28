import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetGraphZero
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Monoform
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.EvaluationSubmodule
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetEvaluation
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetRoots
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPositive

/-! # Monoformness of a normalized induction at an extremal exponent -/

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
set_option maxHeartbeats 1400000 in
/-- An extremal ordinary exponent suffices for monoformness.
The nilpotent Lie algebra u can be the minimal nilradical.

Blueprint: harish_chandra.monoform_induction
-/
theorem monoform_induction [(joint τ d).IsIrreducible]
    {u : Type*} [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (hω : ∀ x, d a x = ω • x) (i : u →ₗ⁅ℂ⁆ q)
    (hi : A.positiveDirections a ⊆ Set.range (A.j.comp i))
    (hg : IsFinitelyGeneratedLieAction ((I).differential.comp (A.j.comp i)))
    (hz : power (Set.range ((action A.r ν d).comp i)) 1 ≠ ⊤)
    (hb : ExcludesRay ((I).differential (e.b a)) ((I).differential '' A.positiveDirections a)
      χ (LinearMap.ker (ε).toLinearMap)) : IsMonoform (I).obj.ρ := by
  have := P.finite
  let μ := (I).differential.comp (A.j.comp i)
  let γ := (action A.r ν d).comp i
  have he := A.evaluation_onto ν hτ hν hν₀
  have hn : Nontrivial E := by
    by_contra! hs
    exact hz (top_unique fun x _ ↦ by rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _)
  have h₀ : (power (Set.range μ) 1).map (ε).toLinearMap ≠ ⊤ := by
    have h₁ : power (Set.range μ) 1 ≤ (power (Set.range γ) 1).comap (ε).toLinearMap := by
      apply power_le
      rintro _ ⟨X,rfl⟩ v _
      change ε ((I).differential (A.j (i X)) v) ∈ power (Set.range γ) 1
      rw [compact_evaluation_lie]
      exact apply_mem (Set.mem_range_self X)
        (show ε v ∈ power (Set.range γ) 0 from Submodule.mem_top)
    exact fun h ↦ hz (top_unique (h ▸ Submodule.map_le_iff_le_comap.mpr h₁))
  have hχ (v : (I).obj) : (ε).toLinearMap ((I).differential (e.b a) v) =
      χ • (ε).toLinearMap v := by
    change ε ((I).differential (e.b a) v) = χ • ε v
    rw [← A.jt, compact_evaluation_lie]
    change d (A.r (A.t a)) (ε v) + (ν (A.r (A.t a)) + halfTrace A.r (A.t a)) • ε v = _
    rw [A.rt,hω,add_smul (ν a + _),add_comm]
  have := irreducible A.r ν τ d (fun x ↦ ⟨_,A.rt x⟩)
  obtain ⟨S,hs,hN⟩ := positive_grading (I).differential (A.positive_eigen a)
  refine monoform_iff_graph.mpr ⟨he.nontrivial,fun R hr ht v hv h' ↦
    graph_zero (π := (I).obj.ρ) (q := (ε).toLinearMap)
      (evaluate_submodule P (inclusion e.i A.j) (joint τ (action A.r ν d)))
      μ hg ?_ ⟨FreeMonoid.of (.inr (e.b a)),rfl⟩ hχ h₀ ?_ hs hN hb R hr ht hv h'⟩
  · rintro _ ⟨X,rfl⟩
    exact ⟨FreeMonoid.of (.inr (A.j (i X))),rfl⟩
  rintro _ ⟨Y,hY,rfl⟩
  obtain ⟨X,rfl⟩ := hi hY
  exact ⟨X,rfl⟩

end Langlands.HarishChandra.Parabolic
