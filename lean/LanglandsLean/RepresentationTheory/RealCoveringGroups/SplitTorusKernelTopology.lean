import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitTorusLogarithm
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# The kernel of the original split Cartan projection

The original torus exponential and split logarithm give a homeomorphism
between the entire original torus Lie algebra and the finite-projection
kernel. Contractibility and the two connectedness properties are therefore
conclusions. All split central directions are retained.

`Multiplicative` writes the additive logarithm as a group homomorphism.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj Topology ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "V" T:arg => (Fin (realPointsDimension (Over.left (Grp.X T))) → ℝ)
local notation "Chart" T:arg => 𝓘(ℝ, V T)

local instance torusKernelOver (T : Grp (Over S)) : T.X.left.Over S := ⟨T.X.hom⟩
local instance torusKernelGrpObj (T : Grp (Over S)) :
    GrpObj (T.X.left.asOver S) := T.grp
local instance torusKernelTopology (T : Grp (Over S)) :
    TopologicalSpace (pt ⟶ T.X) := realPointsTopology T.X.left
local instance torusKernelTopologicalGroup (T : Grp (Over S)) [IsAffine T.X.left] :
    IsTopologicalGroup (pt ⟶ T.X) := realPoints_isTopologicalGroup (G := T.X.left)
local instance torusKernelCharts (T : Grp (Over S)) [IsAffine T.X.left]
    [Smooth (T.X.left ↘ S)] : ChartedSpace (V T) (pt ⟶ T.X) :=
  realPointsChartedSpace T.X.left
local instance torusKernelLieGroup (T : Grp (Over S)) [IsAffine T.X.left]
    [Smooth (T.X.left ↘ S)] : LieGroup (Chart T) ∞ (pt ⟶ T.X) :=
  realPoints_lieGroup T.X.left
local instance torusKernelT2 (T : Grp (Over S)) [IsAffine T.X.left] :
    T2Space (pt ⟶ T.X) := realPoints_t2Space T.X.left
local instance torusKernelRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

section Kernel

variable (T : Grp (Over S)) (hT : IsSplitTorus ℝ T)
  [IsAffine T.X.left] [Smooth (T.X.left ↘ S)]
  {G : Type*} [Group G] [TopologicalSpace G] (M : Subgroup G) [DiscreteTopology M]
  (j : (pt ⟶ T.X) →* G) (hj : Function.Injective j)
  (m : (pt ⟶ T.X) →* M) (hm : Continuous m)
  (logA : (pt ⟶ T.X) →* Multiplicative (GroupLieAlgebra (Chart T) (pt ⟶ T.X)))
  (hlog : ContMDiff (Chart T) 𝓘(ℝ, V T) ∞
    (fun t ↦ LieGroups.lieAlgebraModelEquiv (I := Chart T) (G := pt ⟶ T.X)
      (logA t).toAdd))
  (hfactor : ∀ t, (m t : G) * j (lieGroupExp (I := Chart T) (logA t).toAdd) = j t)

local notation "𝔱" => GroupLieAlgebra (Chart T) (pt ⟶ T.X)

include hT hj hm hlog hfactor

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The original exponential identifies the full split torus Lie algebra
homeomorphically with the kernel of its prescribed finite projection.
The inverse is the original split logarithm.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_homeomorph_splitTorus_projection_ker :
    ∃ e : 𝔱 ≃ₜ m.ker,
      (∀ X, (e X : pt ⟶ T.X) = lieGroupExp (I := Chart T) X) ∧
      ∀ t, e.symm t = (logA t).toAdd := by
  let c := LieGroups.lieAlgebraModelEquiv (I := Chart T) (G := pt ⟶ T.X)
  have hexp : Continuous (lieGroupExp (I := Chart T) (G := pt ⟶ T.X)) :=
    (contMDiff_lieGroupExp (I := Chart T) (G := pt ⟶ T.X)).continuous
  have hmexp (X : 𝔱) : m (lieGroupExp (I := Chart T) X) = 1 := by
    have hc : Continuous (fun v : V T ↦ m (lieGroupExp (I := Chart T) (c.symm v))) :=
      hm.comp (hexp.comp c.symm.continuous)
    have h := (inferInstance : PreconnectedSpace (V T)).constant
      (x := c X) (y := 0) hc
    simpa only [c.symm_apply_apply, map_zero, lieGroupExp_zero, map_one] using h
  let f (X : 𝔱) : m.ker := ⟨lieGroupExp (I := Chart T) X, hmexp X⟩
  let g (t : m.ker) : 𝔱 := (logA t).toAdd
  have hright (t : m.ker) : f (g t) = t := by
    apply Subtype.ext
    have h := hfactor (t : pt ⟶ T.X)
    rw [show m (t : pt ⟶ T.X) = 1 from t.property, Subgroup.coe_one, one_mul] at h
    exact hj h
  have hleft (X : 𝔱) : g (f X) = X := by
    apply injective_splitTorus_lieGroupExp T hT
    exact congrArg (fun t : m.ker ↦ (t : pt ⟶ T.X)) (hright (f X))
  have hg : Continuous g := by
    have h : Continuous (fun t : m.ker ↦ c.symm (c (logA t).toAdd)) :=
      c.symm.continuous.comp (hlog.continuous.comp
        (show Continuous (fun t : m.ker ↦ (t : pt ⟶ T.X)) from continuous_subtype_val))
    simpa only [Function.comp_def, c.symm_apply_apply] using h
  let e : 𝔱 ≃ₜ m.ker := {
    toFun := f
    invFun := g
    left_inv := hleft
    right_inv := hright
    continuous_toFun := hexp.subtype_mk _
    continuous_invFun := hg }
  exact ⟨e, (fun _ ↦ rfl), (fun _ ↦ rfl)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual finite Cartan projection kernel of the original split torus
is contractible, simply connected and locally path connected.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem splitTorus_projection_ker_topology :
    ContractibleSpace m.ker ∧ SimplyConnectedSpace m.ker ∧ LocallyPathConnectedSpace m.ker := by
  obtain ⟨e, _⟩ := exists_homeomorph_splitTorus_projection_ker T hT M j hj m hm logA hlog hfactor
  let c := LieGroups.lieAlgebraModelEquiv (I := Chart T) (G := pt ⟶ T.X)
  let : ContractibleSpace 𝔱 := c.toHomeomorph.contractibleSpace
  let : LocallyPathConnectedSpace 𝔱 := c.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let : ContractibleSpace m.ker := e.symm.contractibleSpace
  exact ⟨inferInstance, inferInstance, e.symm.isOpenEmbedding.locallyPathConnectedSpace⟩

end Kernel

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The original split Cartan logarithm and finite projection have their
original factor and component identities and a contractible, simply connected,
locally path-connected kernel. Discreteness of the actual compact Cartan is derived.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_splitCartan_logarithm_with_kernel_topology
    (G : Grp (Over S)) [IsAffine G.X.left] (P : Subobject G)
    [IsAffine (P : Grp (Over S)).X.left] [Smooth ((P : Grp (Over S)).X.left ↘ S)]
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ (P : Grp _))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (pt ⟶ G.X))
    (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom) (B : Subgroup (pt ⟶ G.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P pt)
    [CompactSpace (cartanFixedSubgroup θ)] :
    let T : Grp (Over S) := P
    let j : (pt ⟶ T.X) →* (pt ⟶ G.X) :=
      ((yonedaGrp.map P.arrow).app (Opposite.op pt)).hom
    ∃ m : (pt ⟶ T.X) →* compactCartanIntersection θ B,
      ∃ logA : (pt ⟶ T.X) →* Multiplicative (GroupLieAlgebra (Chart T) (pt ⟶ T.X)),
        Continuous m ∧ ContMDiff (Chart T) 𝓘(ℝ, V T) ∞
          (fun t ↦ LieGroups.lieAlgebraModelEquiv (I := Chart T) (G := pt ⟶ T.X)
            (logA t).toAdd) ∧
        (∀ t, (m t : pt ⟶ G.X) * j (lieGroupExp (I := Chart T) (logA t).toAdd) = j t) ∧
        (∀ t, j t ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X) →
          (m t : pt ⟶ G.X) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X)) ∧
        ContractibleSpace m.ker ∧ SimplyConnectedSpace m.ker ∧
          LocallyPathConnectedSpace m.ker := by
  dsimp only
  let T : Grp (Over S) := P
  let j : (pt ⟶ T.X) →* (pt ⟶ G.X) :=
    ((yonedaGrp.map P.arrow).app (Opposite.op pt)).hom
  let M := compactCartanIntersection θ B
  obtain ⟨hfin, _⟩ := compactCartanIntersection_finite_and_sq_eq_one G P hP hT θ B hA
  let : Finite M := hfin
  let : DiscreteTopology M := inferInstance
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : Mono P.arrow.hom.hom := Over.mono_of_mono_left P.arrow.hom.hom
  have hji : Function.Injective j := fun _ _ h ↦ (cancel_mono P.arrow.hom.hom).mp h
  obtain ⟨m, logA, hm, hlog, hfactor, hcomp⟩ :=
    exists_original_splitCartan_logarithm G P hP hT ϑ hϑ θ hreal B hA
  exact ⟨m, logA, hm, hlog, hfactor, hcomp,
    splitTorus_projection_ker_topology T hT M j hji m hm logA hlog hfactor⟩

end Langlands.RealCoveringGroups
