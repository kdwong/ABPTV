import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Analysis.Complex.Basic

/-! # The centralizer of a subset of a complex Lie algebra -/

noncomputable section

namespace Langlands.HarishChandra

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

/-- The Lie subalgebra of elements commuting with all members of a set.

Blueprint: harish_chandra.lie_centralizer
-/
def lieCentralizer (S : Set g) : LieSubalgebra ℂ g where
  carrier := {Y | ∀ X ∈ S, ⁅X,Y⁆ = 0}
  zero_mem' := fun _ _ ↦ lie_zero _
  add_mem' := fun {Y Z} hy hz X hx ↦ by rw [lie_add,hy X hx,hz X hx,zero_add]
  smul_mem' := fun c Y hy X hx ↦ by rw [lie_smul,hy X hx,smul_zero]
  lie_mem' := fun {Y Z} hy hz X hx ↦ by
    rw [leibniz_lie,hy X hx,hz X hx,zero_lie,lie_zero,zero_add]

theorem mem_lieCentralizer (S : Set g) (Y : g) :
    Y ∈ lieCentralizer S ↔ ∀ X ∈ S, ⁅X,Y⁆ = 0 := Iff.rfl

end Langlands.HarishChandra
