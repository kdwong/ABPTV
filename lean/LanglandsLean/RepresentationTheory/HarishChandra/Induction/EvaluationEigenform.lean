import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetEigenforms
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetEvaluation

/-! # An ordinary eigenform on normalized induction -/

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
set_option maxHeartbeats 850000 in
/-- Evaluation followed by any nonzero functional on the inducing
coinvariants supplies a nonzero ordinary eigenform.

Blueprint: harish_chandra.evaluation_eigenform
-/
theorem Splitting.evaluation_eigenform
    {u : Type*} [LieRing u] [LieAlgebra ℂ u]
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (hω : ∀ x, d a x = ω • x) (i : u →ₗ⁅ℂ⁆ q)
    (hz : power (Set.range ((action A.r ν d).comp i)) 1 ≠ ⊤) :
    eigenforms (I).obj.ρ (Set.range fun X ↦ FreeMonoid.of (.inr (A.j (i X))))
      (FreeMonoid.of (.inr (e.b a))) χ ≠ ⊥ := by
  let γ := (action A.r ν d).comp i
  obtain ⟨x,hx⟩ : ∃ x, x ∉ power (Set.range γ) 1 := by
    by_contra! h
    exact hz (top_unique fun y _ ↦ h y)
  obtain ⟨f,hf,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine (Submodule.ne_bot_iff _).mpr ⟨f.comp (ε).toLinearMap, ?_, fun h ↦ ?_⟩
  · apply mem_eigenforms.mpr
    constructor
    · rintro _ ⟨X,rfl⟩ v
      change f (ε ((I).differential (A.j (i X)) v)) = 0
      rw [compact_evaluation_lie]
      have hm : f (γ X (ε v)) ∈ (power (Set.range γ) 1).map f :=
        ⟨_,apply_mem (Set.mem_range_self X)
          (show ε v ∈ power (Set.range γ) 0 from Submodule.mem_top),rfl⟩
      rwa [he, Submodule.mem_bot] at hm
    · intro v
      change f (ε ((I).differential (e.b a) v)) = χ • f (ε v)
      rw [← A.jt, compact_evaluation_lie]
      change f (d (A.r (A.t a)) (ε v) + (ν (A.r (A.t a)) +
        halfTrace A.r (A.t a)) • ε v) = _
      rw [A.rt,hω,add_smul (ν a + _),add_comm, map_add,map_smul,map_smul]
  obtain ⟨v,rfl⟩ := A.evaluation_onto ν hτ hν hν₀ x
  exact hf (LinearMap.congr_fun h v)

end Langlands.HarishChandra.Parabolic
