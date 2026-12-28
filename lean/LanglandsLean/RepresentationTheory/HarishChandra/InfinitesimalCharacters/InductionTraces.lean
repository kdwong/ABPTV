import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradingCharacter
import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.ScalarTraceFamily
import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.TraceNaturality

/-! # Scalar action of covariant traces on normalized induction -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive CompactInduction.additive

variable {H K p q l g E : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  (A : Splitting e q) (B : Splitting e p)
  (ν : LieCharacter ℂ l) {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  (hτ : IsGKModule Q τ d) [(joint τ d).IsIrreducible]
  {a : l}

set_option quotPrecheck false
local notation "I" => (induction A.r ν τ d P e.i A.j)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

include hτ


set_option maxHeartbeats 2500000 in
/-- The scalar identities on normalized induction follow from the
generic simplicity theorem along a grading line through the parameter.

Blueprint: harish_chandra.induction_traces
-/
theorem induction_traces (ho : Opposite A B a)
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ)
    (hk : ∀ Z, killingForm ℂ g (e.b a) (P.embedding Z) = 0)
    (hs : ∀ k, (∀ X, killingForm ℂ g (e.b a) (P.adjoint k X) =
      killingForm ℂ g (e.b a) X) → ∃ h, k = e.i h)
    (hθ : ∃ s : Submodule ℂ g, (∀ X, ∃ Z Y, Y ∈ s ∧ X = P.embedding Z + Y) ∧
      ∀ Y ∈ s, ∀ X ∈ s, ∃ Z, ⁅Y,X⁆ = P.embedding Z)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι g)
    (hT : Osborne.IsCovariant P T) (n : ℕ) :
    ∃ c : ℂ, ∀ v, (T.map (I).differential ^ n).trace v = c • v := by
  obtain ⟨μ,rfl,L,hi,he⟩ := ho.exists_grading_line ν hν hν₀ hk hs hθ
  obtain ⟨σ,h⟩ := A.exists_compact_family μ (fun _ ↦ d) (fun _ ↦ hτ) hi he
  let q := CompactInduction.evaluation P.group e.i τ
  have hj := regular_restriction (G := P.group) (D := Q.group) e.i e.pull e.point
  have hR := admissible_of_evaluation (ρ := (CompactInduction.space P.group e.i τ).toRepresentation)
    e.i hj Q.reductive had q.toLinearMap (q.isIntertwining _ _) h.separates
  have hG := IsCompactFamily.generic_chamber L ho h ho hτ had
  obtain ⟨c,hc⟩ := hT.scalar_family h.compatible hR hG
    (polynomial_action A.j A.r μ d σ h.compatible A.sum q.toLinearMap
      h.separates h.parabolic L.affine) n 0
  obtain ⟨α,_⟩ := h.equiv A.sum 0
  let τ₀ := (induction A.r (μ 0) τ d P e.i A.j).differential
  let u := α.toIntertwiningMap.toLinearMap
  have hu (X v) : u (σ 0 X v) = τ₀ X (u v) :=
    α.toIntertwiningMap.isIntertwining _ _ (FreeMonoid.of (.inr X)) v
  refine ⟨c,fun v ↦ ?_⟩
  obtain ⟨w,rfl⟩ := α.surjective v
  exact (Osborne.trace_natural T u hu n w).symm.trans (by rw [hc,map_smul]; rfl)

end Langlands.HarishChandra.Parabolic
