import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothOneParameterSubgroups
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralDoubleCover
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary


/-!
# Local diffeomorphism of a smooth covering projection

The home node is `unitary_shimura.rank_one_cover_factorization`, in
`RepresentationTheory.RealCoveringGroups`.

A finite kernel gives an injective differential. In the original charts,
a linear left inverse of this differential and the inverse function theorem
give smooth cancellation. Applied to a translated continuous local inverse
of the covering projection, this proves smoothness of that inverse without
assuming equality of dimensions or choosing replacement smooth structures.
The actual projection differential is then proved bijective and Lie-bracket
preserving; its Lie algebra equivalence uses the original tangent Lie brackets.

The central double cover is Ma's existing `AlgebraicDoubleCover`; its actual
projection and original topologies, group operations and charts are unchanged.
This is a background Lie-group assertion used by ABPTV, Definition 4.1 and
the integration discussion on pp. 709–710, not a numbered theorem of the paper.
-/

noncomputable section
open scoped Topology ContDiff Manifold
open Set Function Filter
namespace Langlands.RealCoveringGroups

private theorem contDiffAt_of_comp_of_injective_derivative
    {E F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : E → F} {g : P → E} {x : P}
    (hf : ContDiffAt ℝ ∞ f (g x)) (hinj : Function.Injective (fderiv ℝ f (g x)))
    (hg : ContinuousAt g x) (hfg : ContDiffAt ℝ ∞ (f ∘ g) x) :
    ContDiffAt ℝ ∞ g x := by
  obtain ⟨L, hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hinj
  have hLf : ContDiffAt ℝ ∞ (L ∘ f) (g x) := L.contDiff.contDiffAt.comp _ hf
  have hder : HasFDerivAt (L ∘ f) (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap (g x) := by
    convert L.hasFDerivAt.comp (g x) (hf.differentiableAt (by simp)).hasFDerivAt using 1
    ext y
    exact (hL y).symm
  let k := hLf.localInverse hder (by simp)
  have hk : ContDiffAt ℝ ∞ k ((L ∘ f) (g x)) := hLf.to_localInverse hder (by simp)
  have hleft : ∀ᶠ y in 𝓝 (g x), k ((L ∘ f) y) = y :=
    (hLf.hasStrictFDerivAt' hder (by simp)).eventually_left_inverse
  have hcomp : ContDiffAt ℝ ∞ (k ∘ L ∘ f ∘ g) x :=
    hk.comp x (L.contDiff.contDiffAt.comp x hfg)
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hg.eventually hleft] with y hy
  exact hy.symm

section ManifoldCancellation
variable {E F P H H' H'' M N Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {K : ModelWithCorners ℝ P H''}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]
  [TopologicalSpace Q] [ChartedSpace H'' Q]
  [BoundarylessManifold I M] [BoundarylessManifold K Q]

/-- A continuous map is smooth at a point if its composite with a smooth
 map having injective actual differential is smooth there. The intermediate
 model space is complete, the final model space is finite-dimensional,
 and the original intermediate and domain manifolds are boundaryless.

Blueprint: unitary_shimura.rank_one_cover_factorization
-/
theorem contMDiffAt_of_comp_of_injective_mfderiv
    {f : M → N} {g : Q → M} {x : Q}
    (hf : ContMDiffAt I J ∞ f (g x))
    (hinj : Function.Injective (mfderiv I J f (g x)))
    (hg : ContinuousAt g x) (hfg : ContMDiffAt K J ∞ (f ∘ g) x) :
    ContMDiffAt K I ∞ g x := by
  have hrI : Set.range I ∈ 𝓝 (extChartAt I (g x) (g x)) :=
    mem_interior_iff_mem_nhds.mp BoundarylessManifold.isInteriorPoint
  have hrK : Set.range K ∈ 𝓝 (extChartAt K x x) :=
    mem_interior_iff_mem_nhds.mp BoundarylessManifold.isInteriorPoint
  let fc := writtenInExtChartAt I J (g x) f
  let gc := writtenInExtChartAt K I x g
  have hgc : gc (extChartAt K x x) = extChartAt I (g x) (g x) := by
    simp [gc, writtenInExtChartAt]
  have hfc : ContDiffAt ℝ ∞ fc (extChartAt I (g x) (g x)) :=
    ((contMDiffAt_iff.mp hf).2).contDiffAt hrI
  have hdf : Function.Injective (fderiv ℝ fc (extChartAt I (g x) (g x))) := by
    rw [(hf.mdifferentiableAt (by simp)).mfderiv, fderivWithin_of_mem_nhds hrI] at hinj
    exact hinj
  have hgccont : ContinuousAt gc (extChartAt K x x) := by
    have ht : ContinuousAt (g ∘ (extChartAt K x).symm) (extChartAt K x x) := by
      exact hg.comp_of_eq (continuousAt_extChartAt_symm x) (extChartAt_to_inv x)
    exact (continuousAt_extChartAt (I := I) (g x)).comp_of_eq ht (by simp)
  have hfgc : ContDiffAt ℝ ∞ (fc ∘ gc) (extChartAt K x x) := by
    have hs := ((contMDiffAt_iff.mp hfg).2).contDiffAt hrK
    apply hs.congr_of_eventuallyEq
    have ht : ContinuousAt (g ∘ (extChartAt K x).symm) (extChartAt K x x) := by
      exact hg.comp_of_eq (continuousAt_extChartAt_symm x) (extChartAt_to_inv x)
    have hevent : ∀ᶠ z in 𝓝 (extChartAt K x x),
        g ((extChartAt K x).symm z) ∈ (extChartAt I (g x)).source := by
      apply ht.eventually
      change (extChartAt I (g x)).source ∈ 𝓝 ((g ∘ (extChartAt K x).symm) (extChartAt K x x))
      simpa only [Function.comp_apply, extChartAt_to_inv] using
        (extChartAt_source_mem_nhds (I := I) (g x))
    filter_upwards [hevent] with z hz
    simp only [fc, gc, writtenInExtChartAt, Function.comp_apply]
    rw [(extChartAt I (g x)).left_inv hz]
  apply contMDiffAt_iff.mpr
  refine ⟨hg, ?_⟩
  apply ContDiffAt.contDiffWithinAt
  change ContDiffAt ℝ ∞ gc (extChartAt K x x)
  apply contDiffAt_of_comp_of_injective_derivative (f := fc) (g := gc)
  · simpa only [hgc] using hfc
  · simpa only [hgc] using hdf
  · exact hgccont
  · exact hfgc

end ManifoldCancellation

section CoveringHomomorphism
variable {E F H H' G D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [Group D] [TopologicalSpace D] [ChartedSpace H' D] [LieGroup J ∞ D]
  [BoundarylessManifold I G] [BoundarylessManifold J D] [T2Space G] [T2Space D]

/-- A smooth covering homomorphism of finite-dimensional Hausdorff real Lie
 groups without boundary is a local diffeomorphism if its kernel is finite.
 The smooth structures on both original groups are retained.

Blueprint: unitary_shimura.rank_one_cover_factorization
-/
theorem isLocalDiffeomorph_of_finite_ker
    (f : G →* D) [Finite f.ker] (hf : ContMDiff I J ∞ f)
    (hcover : IsCoveringMap (f : G → D)) : IsLocalDiffeomorph I J ∞ f := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : IsTopologicalGroup D := topologicalGroup_of_lieGroup J ∞
  have hinj := injective_mfderiv_of_finite_ker f hf
  intro x
  let e := (hcover.isLocalHomeomorph.localInverseAt x).symm
  have heq : (e : G → D) = f := hcover.isLocalHomeomorph.localInverseAt_symm x
  refine ⟨{
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := ?_
    contMDiffOn_invFun := ?_ }, ?_, ?_⟩
  · change ContMDiffOn I J ∞ e e.source
    rw [heq]
    exact hf.contMDiffOn
  · intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    change ContMDiffAt J I ∞ e.symm y
    let a := e.symm y
    let g : D → G := fun z ↦ a⁻¹ * e.symm z
    have hg0 : g y = 1 := inv_mul_cancel a
    have hg : ContinuousAt g y := by
      exact continuousAt_const.mul (e.symm.continuousAt hy)
    have hfg : ContMDiffAt J J ∞ (f ∘ g) y := by
      apply (contMDiffAt_const.mul contMDiffAt_id).congr_of_eventuallyEq
      filter_upwards [e.open_target.mem_nhds hy] with z hz
      change f (a⁻¹ * e.symm z) = f a⁻¹ * z
      rw [map_mul, ← heq, e.right_inv hz]
    have hgs : ContMDiffAt J I ∞ g y := by
      apply contMDiffAt_of_comp_of_injective_mfderiv (I := I) (J := J) (K := J) (f := f)
      · rw [hg0]
        exact hf.contMDiffAt
      · rw [hg0]
        exact hinj
      · exact hg
      · exact hfg
    have hs := (contMDiffAt_const (c := a)).mul hgs
    change ContMDiffAt J I ∞ (fun z ↦ a * g z) y at hs
    simpa only [g, mul_inv_cancel_left] using hs
  · exact hcover.isLocalHomeomorph.self_mem_localInverseAt_target
  · intro y _
    exact congrFun heq.symm y

/-- The actual projection of a smooth central double cover of finite-dimensional
 Hausdorff boundaryless real Lie groups is a local diffeomorphism for the
 specified smooth structures.

Blueprint: unitary_shimura.rank_one_cover_factorization
-/
theorem IsLieGroupDoubleCover.isLocalDiffeomorph
    {C : RealCoveringGroup.AlgebraicDoubleCover D G}
    (hC : IsLieGroupDoubleCover (IG := J) (IE := I) C) :
    IsLocalDiffeomorph I J ∞ (C.proj : G → D) := by
  let : Finite C.proj.ker := proj_ker_finite C
  exact isLocalDiffeomorph_of_finite_ker C.proj hC.2 hC.1

end CoveringHomomorphism

section CoveringLieAlgebra

open VectorField

variable {E F H H' G D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [Group D] [TopologicalSpace D] [ChartedSpace H' D] [LieGroup J ∞ D]
  [BoundarylessManifold I G] [BoundarylessManifold J D] [T2Space G] [T2Space D]

local instance coverDifferentialSourceLieGroupMinSmoothness : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)
local instance coverDifferentialTargetLieGroupMinSmoothness : LieGroup J (minSmoothness ℝ 3) D :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

/-- The actual differential of the original smooth double-cover projection
is bijective at every point, for the specified smooth structures.

Blueprint: unitary_shimura.rank_one_cover_factorization
-/
theorem IsLieGroupDoubleCover.bijective_mfderiv
    {C : RealCoveringGroup.AlgebraicDoubleCover D G}
    (hC : IsLieGroupDoubleCover (IG := J) (IE := I) C) (x : G) :
    Function.Bijective (mfderiv I J C.proj x) :=
  (hC.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x).bijective

/-- The actual differential of the covering projection at the identity
preserves the existing brackets defined by left-invariant vector fields.

Blueprint: unitary_shimura.rank_one_cover_factorization
-/
theorem IsLieGroupDoubleCover.mfderiv_map_lie
    {C : RealCoveringGroup.AlgebraicDoubleCover D G}
    (hC : IsLieGroupDoubleCover (IG := J) (IE := I) C)
    (v w : GroupLieAlgebra I G) :
    mfderiv I J C.proj (1 : G) ⁅v, w⁆ =
      @Bracket.bracket (GroupLieAlgebra J D) (GroupLieAlgebra J D) inferInstance
        (mfderiv I J C.proj (1 : G) v) (mfderiv I J C.proj (1 : G) w) := by
  let d : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra J D := mfderiv I J C.proj (1 : G)
  have hd := hC.isLocalDiffeomorph
  have hnat (x : G) (u : GroupLieAlgebra I G) :
      mfderiv I J C.proj x (mulInvariantVectorField u x) =
        mulInvariantVectorField (d u) (C.proj x) := by
    have heq : (C.proj : G → D) ∘ (x * ·) = ((C.proj x) * ·) ∘ C.proj :=
      funext (fun y ↦ C.proj.map_mul x y)
    have h := mfderiv_comp (I' := I) (I'' := J) (1 : G)
      (hC.2.mdifferentiableAt (by simp))
      ((contMDiff_mul_left (n := ∞) (a := x)).mdifferentiableAt (by simp))
    rw [heq,
      mfderiv_comp (I' := J) (I'' := J) (1 : G)
      ((contMDiff_mul_left (n := ∞) (a := C.proj x)).mdifferentiableAt (by simp))
      (hC.2.mdifferentiableAt (by simp))] at h
    rw [mul_one, C.proj.map_one] at h
    exact congrArg (fun A ↦ A u) h.symm
  have hpb (u : GroupLieAlgebra I G) :
      mpullback I J C.proj (mulInvariantVectorField (d u)) =
        mulInvariantVectorField u := by
    funext x
    rw [mpullback_apply, ← hnat]
    let e := hd.mfderivToContinuousLinearEquiv (by simp) x
    change (mfderiv I J C.proj x).inverse
      (mfderiv I J C.proj x (mulInvariantVectorField u x)) = _
    rw [show (mfderiv I J C.proj x).inverse = (e.symm : _ →L[ℝ] _) from
      ContinuousLinearMap.inverse_equiv e]
    exact e.symm_apply_apply (mulInvariantVectorField u x)
  have h := mpullback_mlieBracket
    (mdifferentiableAt_mulInvariantVectorField (d v))
    (mdifferentiableAt_mulInvariantVectorField (d w))
    (hC.2.contMDiffAt (x := (1 : G))) (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact ENat.LEInfty.out)
  rw [hpb, hpb] at h
  simp only [mpullback_apply] at h
  rw [C.proj.map_one] at h
  change d.inverse ⁅d v, d w⁆ = ⁅v, w⁆ at h
  let e : GroupLieAlgebra I G ≃L[ℝ] GroupLieAlgebra J D :=
    hd.mfderivToContinuousLinearEquiv (by simp) (1 : G)
  have heq : d.inverse = (e.symm : GroupLieAlgebra J D →L[ℝ] GroupLieAlgebra I G) := ContinuousLinearMap.inverse_equiv e
  rw [heq] at h
  have h' := congrArg d h
  exact h'.symm.trans (e.apply_symm_apply ⁅d v, d w⁆)

/-- The Lie algebra equivalence induced by the actual differential of the
original smooth double-cover projection. Both Lie brackets are Mathlib's
existing tangent Lie brackets, not brackets transported across an equivalence.

Blueprint: unitary_shimura.rank_one_cover_factorization
-/
def doubleCoverDifferential
    {C : RealCoveringGroup.AlgebraicDoubleCover D G}
    (hC : IsLieGroupDoubleCover (IG := J) (IE := I) C) :
    GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ GroupLieAlgebra J D :=
  { (hC.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) (1 : G)).toLinearEquiv with
    map_lie' := fun {v w} ↦ IsLieGroupDoubleCover.mfderiv_map_lie hC v w }

/-- The covering Lie algebra equivalence evaluates by the actual manifold
derivative of the original projection at the identity.

Blueprint: unitary_shimura.rank_one_cover_factorization
-/
@[simp] theorem doubleCoverDifferential_apply
    {C : RealCoveringGroup.AlgebraicDoubleCover D G}
    (hC : IsLieGroupDoubleCover (IG := J) (IE := I) C)
    (v : GroupLieAlgebra I G) :
    doubleCoverDifferential hC v = mfderiv I J C.proj (1 : G) v := rfl

end CoveringLieAlgebra

end Langlands.RealCoveringGroups
