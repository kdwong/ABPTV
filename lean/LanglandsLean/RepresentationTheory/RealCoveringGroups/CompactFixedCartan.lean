import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedDifferential
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ComplexCartanRootSpaces

/-!
# The original fundamental Cartan in the represented compact Lie algebra

Home node: unitary_shimura.compact_fixed_cartan.
The compact Cartan is the existing comap under the actual differential.
Its nilpotence and self-normalization are proved, and the covering case
uses the proved original fixed-subgroup tangent range.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule
open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

/-- An injective Lie homomorphism onto the fixed algebra pulls a fundamental
ambient Cartan back to a Cartan of its actual domain Lie algebra.

Blueprint: unitary_shimura.compact_fixed_cartan
-/
theorem isCartanSubalgebra_comap_of_fixed_range
    {U L : Type*} [LieRing U] [LieAlgebra ℝ U] [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] [LieAlgebra.IsSemisimple ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (d : U →ₗ⁅ℝ⁆ L) (hd : Function.Injective d)
    (hr : LinearMap.range d.toLinearMap = (fixedLieSubalgebra θ).toSubmodule)
    (b : LieSubalgebra ℝ L) [b.IsCartanSubalgebra]
    (hcent : ∀ x : fixedLieSubalgebra θ,
      (∀ y ∈ b ⊓ fixedLieSubalgebra θ, ⁅(x : L), y⁆ = 0) ↔ (x : L) ∈ b) :
    (b.comap d).IsCartanSubalgebra := by
  let a := b.comap d
  let q : a →ₗ⁅ℝ⁆ b :=
    { toFun x := ⟨d x, x.property⟩
      map_add' x y := Subtype.ext (d.map_add (x : U) (y : U))
      map_smul' r x := Subtype.ext (d.map_smul r (x : U))
      map_lie' {x y} := Subtype.ext (d.map_lie (x : U) (y : U)) }
  have hq : Function.Injective q := by
    intro x y h
    exact Subtype.ext (hd (congrArg Subtype.val h))
  have hnil : LieRing.IsNilpotent a := hq.lieAlgebra_isNilpotent
  have hfix (x : U) : d x ∈ fixedLieSubalgebra θ := by
    change d x ∈ (fixedLieSubalgebra θ).toSubmodule
    rw [← hr]
    exact ⟨x, rfl⟩
  refine ⟨hnil, le_antisymm ?_ a.le_normalizer⟩
  intro x hx
  change d x ∈ b
  apply (hcent ⟨d x, hfix x⟩).mp
  intro y hy
  have hyb : y ∈ b := hy.1
  have hyf : y ∈ fixedLieSubalgebra θ := hy.2
  have hyr : y ∈ LinearMap.range d.toLinearMap := by rw [hr]; exact hyf
  obtain ⟨u, hu⟩ := hyr
  change d u = y at hu
  have hua : u ∈ a := by change d u ∈ b; rw [hu]; exact hyb
  have hbr : ⁅x, u⁆ ∈ a := (a.mem_normalizer_iff x).mp hx u hua
  have hwb : ⁅d x, y⁆ ∈ b := by
    change d ⁅x, u⁆ ∈ b at hbr
    rwa [d.map_lie, hu] at hbr
  have hwf : ⁅d x, y⁆ ∈ fixedLieSubalgebra θ :=
    (fixedLieSubalgebra θ).lie_mem (hfix x) hyf
  have hyw : ⁅y, ⁅d x, y⁆⁆ = 0 :=
    congrArg Subtype.val (trivial_lie_zero b b ⟨y, hyb⟩ ⟨_, hwb⟩)
  have hB : killingForm ℝ L ⁅d x, y⁆ ⁅d x, y⁆ = 0 := by
    change traceForm ℝ L L ⁅d x, y⁆ ⁅d x, y⁆ = 0
    rw [traceForm_apply_lie_apply, hyw, map_zero]
  by_contra hw
  exact (ne_of_lt (hθ.killingForm_neg hwf hw)) hB

end Langlands.RealCoveringGroups
