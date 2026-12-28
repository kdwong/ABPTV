import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneDegree

/-! # Symbols on the product of the graded quotients -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g u V : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  [AddCommGroup V] [Module ℂ V]
  (σ : g →ₗ⁅ℂ⁆ End ℂ V) (W : Submodule ℂ V) (i : u →ₗ⁅ℂ⁆ g)

/-- The product of subspaces in the space of sequences.

Blueprint: harish_chandra.osborne_series
-/
def series (F : ℕ → Submodule ℂ V) : Submodule ℂ (ℕ → V) where
  carrier := {v | ∀ n, v n ∈ F n}
  zero_mem' := fun n ↦ (F n).zero_mem
  add_mem' hv hw := fun n ↦ (F n).add_mem (hv n) (hw n)
  smul_mem' c _ hv := fun n ↦ (F n).smul_mem c (hv n)

/-- The sequences of denominators as a subspace of the numerator.

Blueprint: harish_chandra.osborne_series
-/
def denominator : Submodule ℂ (series (filtration σ W)) :=
  (series (lower σ W i)).comap (series (filtration σ W)).subtype

/-- The Lie operator on sequences with a shift of one degree.

Blueprint: harish_chandra.osborne_series
-/
def liftAction : g →ₗ[ℂ] End ℂ (series (filtration σ W)) where
  toFun X :=
    { toFun := fun v ↦ ⟨fun n ↦ Nat.casesOn n 0 (fun k ↦ σ X (v.val k)), by
        intro n
        cases n with
        | zero => exact Submodule.zero_mem _
        | succ k => exact act_mem σ W X (v.property k)⟩
      map_add' := fun v w ↦ by
        refine Subtype.ext (funext fun n ↦ ?_)
        cases n with
        | zero => exact (zero_add (0 : V)).symm
        | succ k => exact map_add (σ X) (v.val k) (w.val k)
      map_smul' := fun c v ↦ by
        refine Subtype.ext (funext fun n ↦ ?_)
        cases n with
        | zero => exact (smul_zero c).symm
        | succ k => exact map_smul (σ X) c (v.val k) }
  map_add' X Y := by
    refine LinearMap.ext fun v ↦ Subtype.ext (funext fun n ↦ ?_)
    cases n with
    | zero => exact (zero_add (0 : V)).symm
    | succ k => exact DFunLike.congr_fun (map_add σ X Y) (v.val k)
  map_smul' c X := by
    refine LinearMap.ext fun v ↦ Subtype.ext (funext fun n ↦ ?_)
    cases n with
    | zero => exact (smul_zero c).symm
    | succ k => exact DFunLike.congr_fun (map_smul σ c X) (v.val k)

/-- The degree-one symbols of the action on the quotient by the
symbols of the subalgebra.

Blueprint: harish_chandra.osborne_series
-/
def symbol : g →ₗ[ℂ] End ℂ ((series (filtration σ W)) ⧸ denominator σ W i) where
  toFun X := (denominator σ W i).mapQ _ (liftAction σ W X) (by
    intro v hv n
    cases n with
    | zero => exact Submodule.zero_mem _
    | succ k => exact act_lower σ W i X k (hv k))
  map_add' X Y := by
    refine LinearMap.ext fun z ↦ ?_
    obtain ⟨v,rfl⟩ := (denominator σ W i).mkQ_surjective z
    exact (congrArg (denominator σ W i).mkQ
      (DFunLike.congr_fun (map_add (liftAction σ W) X Y) v)).trans
        (map_add (denominator σ W i).mkQ _ _)
  map_smul' c X := by
    refine LinearMap.ext fun z ↦ ?_
    obtain ⟨v,rfl⟩ := (denominator σ W i).mkQ_surjective z
    exact (congrArg (denominator σ W i).mkQ
      (DFunLike.congr_fun (map_smul (liftAction σ W) c X) v)).trans
        (map_smul (denominator σ W i).mkQ c _)

end Langlands.HarishChandra.Osborne
