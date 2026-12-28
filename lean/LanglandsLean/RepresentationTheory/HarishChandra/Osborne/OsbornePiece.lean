import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneSeries

/-! # A single homogeneous term of the product of degree quotients -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g u V : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  [AddCommGroup V] [Module ℂ V]
  (σ : g →ₗ⁅ℂ⁆ End ℂ V) (W : Submodule ℂ V) (i : u →ₗ⁅ℂ⁆ g)

/-- The class of an element placed in a single degree.

Blueprint: harish_chandra.osborne_piece
-/
def piece (n : ℕ) : filtration σ W n →ₗ[ℂ] ((series (filtration σ W)) ⧸ denominator σ W i) :=
  (denominator σ W i).mkQ.comp
   ({ toFun := fun v ↦ ⟨fun m ↦ if n = m then v.val else 0,by
        intro m
        dsimp only
        split
        · rename_i h
          subst m
          exact v.property
        · exact Submodule.zero_mem _⟩
      map_add' := fun v w ↦ by
        refine Subtype.ext (funext fun m ↦ ?_)
        change (if n = m then v.val+w.val else 0) =
          (if n = m then v.val else 0) + (if n = m then w.val else 0)
        split <;> simp
      map_smul' := fun c v ↦ by
        refine Subtype.ext (funext fun m ↦ ?_)
        change (if n = m then c • v.val else 0) = c • (if n = m then v.val else 0)
        split <;> simp } : filtration σ W n →ₗ[ℂ] series (filtration σ W))

end Langlands.HarishChandra.Osborne
