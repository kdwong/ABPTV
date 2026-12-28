import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FiniteCoinvariants
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.MinimalEvaluation
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetEvaluation

/-! # Minimal coinvariants of the inducing representation -/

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
  (A : Splitting e q)
  (ν : LieCharacter ℂ l) {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  (hτ : IsGKModule Q τ d)
  {a : l} {u : Type*} [LieRing u] [LieAlgebra ℂ u]

set_option quotPrecheck false
local notation "I" => (induction A.r ν τ d P e.i A.j)
local notation "ε" => (compact_evaluation P e.i A.j A.r ν τ d)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Evaluation carries the minimal radical action to the action of
the corresponding Levi radical.

Blueprint: harish_chandra.evaluation_coinvariants
-/
theorem Splitting.evaluation_inclusion
    (M : Set l) (hM : ∀ Y ∈ M, ∃ (Z : l) (c : ℂ), c ≠ 0 ∧ ⁅Z,Y⁆ = c • Y)
    (i : u →ₗ⁅ℂ⁆ g)
    (hi : Submodule.span ℂ (Set.range i) =
      Submodule.span ℂ (A.positiveDirections a ∪ e.b '' M))
    : power (Set.range ((I).differential.comp i)) 1 ≤
      (power (d '' M) 1).comap (ε).toLinearMap := by
  let μ := (I).differential.comp i
  have hp : power (Set.range μ) = power ((I).differential '' (A.positiveDirections a ∪ e.b '' M)) := by
    apply power_eq_of_span
    have hh := congrArg (Submodule.map (I).differential.toLinearMap) hi
    rw [Submodule.map_span,Submodule.map_span,← Set.range_comp] at hh
    exact hh
  rw [hp]
  apply power_le
  rintro _ ⟨Z,hZ,rfl⟩ v _
  change ε ((I).differential Z v) ∈ power (d '' M) 1
  rcases hZ with ⟨Y,⟨hy,c,hc,he₀⟩,rfl⟩ | ⟨Y,hY,rfl⟩
  · have h := contracting_action A.r ν d (-(A.t a)) Y hy (neg_neg_of_pos hc)
      (by rw [neg_lie,he₀,Complex.ofReal_neg,neg_smul])
    rw [compact_evaluation_lie,h,LinearMap.zero_apply]
    exact Submodule.zero_mem _
  rw [← A.jt Y,compact_evaluation_lie,A.action_root ν d (hM Y hY)]
  exact apply_mem (Set.mem_image_of_mem d hY)
    (show ε v ∈ power (d '' M) 0 from Submodule.mem_top)

section

variable
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]

include hτ in
/-- Finite generation of the induction over the minimal nilradical
already gives finiteness of the inducing coinvariants.

Blueprint: harish_chandra.evaluation_coinvariants
-/
theorem Splitting.finite_inducing_coinvariants
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (M : Set l) (hM : ∀ Y ∈ M, ∃ (Z : l) (c : ℂ), c ≠ 0 ∧ ⁅Z,Y⁆ = c • Y)
    (i : u →ₗ⁅ℂ⁆ g)
    (hi : Submodule.span ℂ (Set.range i) =
      Submodule.span ℂ (A.positiveDirections a ∪ e.b '' M))
    (hg : IsFinitelyGeneratedLieAction ((I).differential.comp i)) :
    Module.Finite ℂ (E ⧸ power (d '' M) 1) := by
  let L := power (Set.range ((I).differential.comp i)) 1
  let U := power (d '' M) 1
  let r := L.mapQ U (ε).toLinearMap (A.evaluation_inclusion ν M hM i hi)
  have : Module.Finite ℂ ((I).obj ⧸ L) := finite_coinvariants _ hg
  apply Module.Finite.of_surjective r
  intro z
  obtain ⟨w,rfl⟩ := U.mkQ_surjective z
  obtain ⟨v,rfl⟩ := A.evaluation_onto ν hτ hν hν₀ w
  exact ⟨L.mkQ v,rfl⟩

end

/-- The evaluation kernel is stable under the Levi action.

Blueprint: harish_chandra.evaluation_coinvariants
-/
theorem Splitting.stable_evaluation_kernel (X : l) :
    ∀ v ∈ LinearMap.ker (ε).toLinearMap, (I).differential (e.b X) v ∈
      LinearMap.ker (ε).toLinearMap := by
  intro v hv
  change ε ((I).differential (e.b X) v) = 0
  rw [← A.jt,compact_evaluation_lie,show ε v = 0 from hv,map_zero]

end Langlands.HarishChandra.Parabolic
