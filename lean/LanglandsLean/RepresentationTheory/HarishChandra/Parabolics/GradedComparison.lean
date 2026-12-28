import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedGraph
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.HalfTraceChange
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.IsCompactFamily

/-! # The half trace and the compact realization depend only on the graded graph -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {a : l}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Representation (IntertwiningMap)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : Type*} [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  {A : Splitting e p} {B : Splitting e q}

set_option maxHeartbeats 1400000 in
/-- A change of presentation of a graded parabolic preserves the half trace.

Blueprint: harish_chandra.graded_comparison
-/
theorem Splitting.IsGradedBy.equiv (hA : A.IsGradedBy a) (hB : B.IsGradedBy a) :
    ∃! φ : p ≃ₗ⁅ℂ⁆ q, (∀ X, B.j (φ X) = A.j X) ∧ (∀ X, B.r (φ X) = A.r X) ∧
      ∀ X, halfTrace B.r (φ X) = halfTrace A.r X := by
  have h (X : p) := (hB _ _).mpr ((hA.projection X (A.r X)).mp rfl)
  have k (Y : q) := (hA _ _).mpr ((hB.projection Y (B.r Y)).mp rfl)
  choose f hf hr using h
  choose F hF _ using k
  let φ : p ≃ₗ⁅ℂ⁆ q :=
    { toFun := f
      invFun := F
      left_inv := fun X ↦ A.injective (by rw [hF,hf])
      right_inv := fun Y ↦ B.injective (by rw [hf,hF])
      map_add' := fun X Y ↦ B.injective (by rw [hf,map_add,map_add,hf,hf])
      map_smul' := fun c X ↦ B.injective (by
        change B.j (f (c • X)) = B.j (c • f X)
        rw [hf,map_smul,map_smul,hf])
      map_lie' := fun {X Y} ↦ B.injective (by rw [hf,A.j.map_lie,B.j.map_lie,hf,hf]) }
  refine ⟨φ,⟨hf,hr,halfTrace_change B.r A.r φ (fun X ↦ by
    change B.r (f X) = 0 ↔ _
    rw [hr])⟩,fun ψ hψ ↦ ?_⟩
  exact LieEquiv.ext fun X ↦ B.injective ((hψ.1 X).trans (hf X).symm)

variable {Ω E V : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E}
  {ν : Ω → LieCharacter ℂ l} {d : Ω → l →ₗ⁅ℂ⁆ Module.End ℂ E}
  {σ : Ω → g →ₗ⁅ℂ⁆ Module.End ℂ V} {ev : IntertwiningMap (ρ.comp e.i) τ}

set_option maxHeartbeats 1100000 in
/-- The original compact family satisfies the evaluation law for either splitting.

Blueprint: harish_chandra.graded_comparison
-/
theorem IsCompactFamily.change_grading (h : IsCompactFamily P A.j A.r ν d σ ev)
    (hA : A.IsGradedBy a) (hB : B.IsGradedBy a) :
    IsCompactFamily P B.j B.r ν d σ ev := by
  obtain ⟨φ,⟨hj,hr,ht⟩,_⟩ := hB.equiv hA
  refine ⟨h.compatible,fun z Y v ↦ ?_,h.separates,h.full⟩
  rw [← hj,h.parabolic]
  change d z (A.r (φ Y)) (ev v) + (ν z (A.r (φ Y)) + halfTrace A.r (φ Y)) • ev v =
    d z (B.r Y) (ev v) + (ν z (B.r Y) + halfTrace B.r Y) • ev v
  rw [hr,ht]

end Langlands.HarishChandra.Parabolic
