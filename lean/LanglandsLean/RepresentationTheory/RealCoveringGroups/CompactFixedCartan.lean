import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveredFixedCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces
import Mathlib.Algebra.Lie.Weights.Killing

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

local instance compactFixedCartanRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {EG HG G E EK HK : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [T2Space G]
  [Group E] [TopologicalSpace E] [T2Space E]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [IK.Boundaryless]

local instance compactFixedCartanCompleteSource : CompleteSpace EK :=
  FiniteDimensional.complete ℝ EK
local instance compactFixedCartanCompleteTarget : CompleteSpace EG :=
  FiniteDimensional.complete ℝ EG

local instance compactFixedCartanTargetFinite : FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

/-- The actual compact projection differential pulls the original
fundamental Cartan back to a real Cartan and its complexification.

Blueprint: unitary_shimura.compact_fixed_cartan
-/
theorem isCartanSubalgebra_preimage_fixedCartan_of_cover
    [LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra IG G)]
    (θ : MulAut G) (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    [ChartedSpace HK (C.preimage (cartanFixedSubgroup θ))]
    [LieGroup IK ∞ (C.preimage (cartanFixedSubgroup θ))]
    (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hCartan : IsCartanInvolution (mulAutDifferential θ hθ hθi))
    (hp : IsCoveringMap (C.proj : E → G))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype))
    (b : LieSubalgebra ℝ (GroupLieAlgebra IG G)) [b.IsCartanSubalgebra]
    (hcent : ∀ x : fixedLieSubalgebra (mulAutDifferential θ hθ hθi),
      (∀ y ∈ b ⊓ fixedLieSubalgebra (mulAutDifferential θ hθ hθi),
        ⁅(x : GroupLieAlgebra IG G), y⁆ = 0) ↔ (x : GroupLieAlgebra IG G) ∈ b) :
    let f := C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype
    let d := LieGroups.homLieHom f hi
    (b.comap d).IsCartanSubalgebra ∧
      (complexifiedLieSubalgebra (b.comap d)).IsCartanSubalgebra := by
  intro f d
  let : Finite f.ker := preimage_proj_comp_ker_finite C (cartanFixedSubgroup θ)
  have hd : Function.Injective d := injective_mfderiv_of_finite_ker f hi
  have hr : LinearMap.range d.toLinearMap =
      (fixedLieSubalgebra (mulAutDifferential θ hθ hθi)).toSubmodule :=
    range_mfderiv_preimage_cartanFixedSubgroup θ C hθ hθi hp hi
  have ha := isCartanSubalgebra_comap_of_fixed_range
    (mulAutDifferential θ hθ hθi) hCartan d hd hr b hcent
  let : (b.comap d).IsCartanSubalgebra := ha
  exact ⟨ha, isCartanSubalgebra_complexifiedLieSubalgebra (b.comap d)⟩

end Langlands.RealCoveringGroups
