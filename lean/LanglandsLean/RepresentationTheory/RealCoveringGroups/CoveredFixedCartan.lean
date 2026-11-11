import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedDifferential
import LieGroups.HomomorphismLieAlgebra

/-!
# The original Cartan's fixed part under the covering differential

Home node: unitary_shimura.covered_fixed_cartan.
The isomorphism is the restriction of the actual projection differential.
Its injectivity and its range are proved from the original covering map.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

local instance coveredFixedCartanRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {EG HG G E EK HK : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [IK.Boundaryless]

local instance coveredFixedCartanCompleteSource : CompleteSpace EK :=
  FiniteDimensional.complete ℝ EK
local instance coveredFixedCartanCompleteTarget : CompleteSpace EG :=
  FiniteDimensional.complete ℝ EG

omit [IsTopologicalGroup E] in
/-- The original projection differential restricts to an isomorphism from
the inverse image of the ambient Cartan to its actual fixed part. The range
equality and differential injectivity are derived from the original cover.

Blueprint: unitary_shimura.covered_fixed_cartan
-/
theorem exists_lieEquiv_comap_fixedPart_of_cover
    (θ : MulAut G) (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    [ChartedSpace HK (C.preimage (cartanFixedSubgroup θ))]
    [LieGroup IK ∞ (C.preimage (cartanFixedSubgroup θ))]
    (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hp : IsCoveringMap (C.proj : E → G))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype))
    (b : LieSubalgebra ℝ (GroupLieAlgebra IG G)) :
    let f := C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype
    let d := LieGroups.homLieHom f hi
    ∃ e : b.comap d ≃ₗ⁅ℝ⁆ ↥(b ⊓ fixedLieSubalgebra (mulAutDifferential θ hθ hθi)),
      ∀ X, (e X : GroupLieAlgebra IG G) = d X := by
  intro f d
  let : Finite f.ker := preimage_proj_comp_ker_finite C (cartanFixedSubgroup θ)
  have hd : Function.Injective d := injective_mfderiv_of_finite_ker f hi
  have hr : LinearMap.range d.toLinearMap =
      (fixedLieSubalgebra (mulAutDifferential θ hθ hθi)).toSubmodule :=
    range_mfderiv_preimage_cartanFixedSubgroup θ C hθ hθi hp hi
  have hfix (X : GroupLieAlgebra IK (C.preimage (cartanFixedSubgroup θ))) :
      d X ∈ fixedLieSubalgebra (mulAutDifferential θ hθ hθi) := by
    change d X ∈ (fixedLieSubalgebra (mulAutDifferential θ hθ hθi)).toSubmodule
    rw [← hr]
    exact ⟨X, rfl⟩
  let q : b.comap d →ₗ⁅ℝ⁆ ↥(b ⊓ fixedLieSubalgebra (mulAutDifferential θ hθ hθi)) :=
    { toFun X := ⟨d X, X.property, hfix X⟩
      map_add' X Y := Subtype.ext (d.map_add (X : _) (Y : _))
      map_smul' r X := Subtype.ext (d.map_smul r (X : _))
      map_lie' {X Y} := Subtype.ext (d.map_lie (X : _) (Y : _)) }
  have hqi : Function.Injective q := by
    intro X Y h
    exact Subtype.ext (hd (congrArg Subtype.val h))
  have hqs : Function.Surjective q := by
    intro Y
    have hY : (Y : GroupLieAlgebra IG G) ∈ LinearMap.range d.toLinearMap := by
      rw [hr]
      exact Y.property.2
    obtain ⟨X, hX⟩ := hY
    change d X = (Y : GroupLieAlgebra IG G) at hX
    refine ⟨⟨X, ?_⟩, ?_⟩
    · change d X ∈ b
      rw [hX]
      exact Y.property.1
    · exact Subtype.ext hX
  exact ⟨LieEquiv.ofBijective q ⟨hqi, hqs⟩, fun _ ↦ rfl⟩

end Langlands.RealCoveringGroups
