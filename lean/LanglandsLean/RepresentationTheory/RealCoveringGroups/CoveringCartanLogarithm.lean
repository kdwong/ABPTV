import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringPositiveCartan

/-!
# The logarithm in the actual covering Cartan

The lifted Cartan is the inverse image of the original torus differential
range under the actual covering differential. Its coordinate equivalence
gives the additive logarithm. Its ambient exponential is proved equal to
the actual lifted positive torus factor.

`Multiplicative` writes additive logarithms as group homomorphisms.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Topology
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
local notation "V" T:arg => (Fin (realPointsDimension (Over.left (Grp.X T))) → ℝ)
local notation "Chart" T:arg => 𝓘(ℝ, V T)

local instance coveringLogOver (T : Grp (Over S)) : T.X.left.Over S := ⟨T.X.hom⟩
local instance coveringLogGrpObj (T : Grp (Over S)) :
    GrpObj (T.X.left.asOver S) := T.grp
local instance coveringLogTopology (T : Grp (Over S)) :
    TopologicalSpace (pt ⟶ T.X) := realPointsTopology T.X.left
local instance coveringLogTopologicalGroup (T : Grp (Over S)) [IsAffine T.X.left] :
    IsTopologicalGroup (pt ⟶ T.X) := realPoints_isTopologicalGroup (G := T.X.left)
local instance coveringLogCharts (T : Grp (Over S)) [IsAffine T.X.left]
    [Smooth (T.X.left ↘ S)] : ChartedSpace (V T) (pt ⟶ T.X) :=
  realPointsChartedSpace T.X.left
local instance coveringLogLieGroup (T : Grp (Over S)) [IsAffine T.X.left]
    [Smooth (T.X.left ↘ S)] : LieGroup (Chart T) ∞ (pt ⟶ T.X) :=
  realPoints_lieGroup T.X.left
local instance coveringLogT2 (T : Grp (Over S)) [IsAffine T.X.left] :
    T2Space (pt ⟶ T.X) := realPoints_t2Space T.X.left
local instance coveringLogRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable (T : Grp (Over S)) (hT : IsSplitTorus ℝ T)
  [IsAffine T.X.left] [Smooth (T.X.left ↘ S)]
  {Ehat Hhat E H Ghat G : Type*}
  [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat] [CompleteSpace Ehat]
  [FiniteDimensional ℝ Ehat] [TopologicalSpace Hhat]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  (Ihat : ModelWithCorners ℝ Ehat Hhat) (I : ModelWithCorners ℝ E H)
  [Group Ghat] [TopologicalSpace Ghat] [ChartedSpace Hhat Ghat] [LieGroup Ihat ∞ Ghat]
  [BoundarylessManifold Ihat Ghat] [T2Space Ghat]
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]

include hT

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The original logarithm has values in the actual inverse-image Cartan
under the covering differential. Its coordinate identity and ambient
exponential identify it with the logarithm of the actual lifted positive
factor. The full original torus Lie algebra is retained.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_covering_splitCartan_logarithm
    (q : Ghat →* G) (hq : IsCoveringMap (q : Ghat → G))
    (hd : IsLocalDiffeomorph Ihat I ∞ q)
    (j : (pt ⟶ T.X) →* G) (hj : Function.Injective j)
    (hjs : ContMDiff (Chart T) I ∞ j)
    (B : Subgroup G) (logA : B →* Multiplicative (V T)) :
    let c := LieGroups.lieAlgebraModelEquiv (I := Chart T) (G := pt ⟶ T.X)
    let d := LieGroups.homLieHom (I := Ihat) (J := I) q hd.contMDiff
    let u := LieGroups.homLieHom (I := Chart T) (J := I) j hjs
    let ahat := u.range.comap d
    ∃ (eA : ahat ≃ₗ[ℝ] V T) (loghat : B.comap q →* Multiplicative ahat)
      (a : Multiplicative (V T) →* Ghat),
      (∀ X : ahat, d (X : GroupLieAlgebra Ihat Ghat) = u (c.symm (eA X))) ∧
      ContMDiff 𝓘(ℝ, V T) Ihat ∞ (fun X ↦ a (Multiplicative.ofAdd X)) ∧
      Function.Injective a ∧
      (∀ X, q (a (Multiplicative.ofAdd X)) = j (lieGroupExp (I := Chart T) (c.symm X))) ∧
      (∀ b, eA (loghat b).toAdd = (logA (q.subgroupComap B b)).toAdd) ∧
      ∀ b, lieGroupExp (I := Ihat) ((loghat b).toAdd : GroupLieAlgebra Ihat Ghat) =
        a (logA (q.subgroupComap B b)) := by
  dsimp only
  let c := LieGroups.lieAlgebraModelEquiv (I := Chart T) (G := pt ⟶ T.X)
  let d := LieGroups.homLieHom (I := Ihat) (J := I) q hd.contMDiff
  let u := LieGroups.homLieHom (I := Chart T) (J := I) j hjs
  let ahat := u.range.comap d
  obtain ⟨r, a, hr, ha, hinj, hqa, hexp, _⟩ :=
    exists_lifted_splitTorus_exponential T hT Ihat I q hq hd j hj hjs
  have hu : Function.Injective u := by
    apply (injective_iff_map_eq_zero u).mpr
    intro X hX
    apply injective_splitTorus_lieGroupExp T hT
    apply hj
    have he : j (lieGroupExp (I := Chart T) X) = lieGroupExp (I := I) (u X) :=
      lieGroupExp_naturality j hjs X
    simpa only [hX, lieGroupExp_zero, map_one] using he
  let eU := LieEquiv.ofInjective u hu
  let F : ahat →ₗ[ℝ] u.range := {
    toFun := fun X ↦ ⟨d (X : GroupLieAlgebra Ihat Ghat), X.property⟩
    map_add' := fun X Y ↦ Subtype.ext (d.map_add X Y)
    map_smul' := fun t X ↦ Subtype.ext (d.map_smul t X) }
  have hFb : Function.Bijective F := by
    constructor
    · intro X Y hXY
      apply Subtype.ext
      apply r.injective
      exact (hr X).trans ((congrArg Subtype.val hXY).trans (hr Y).symm)
    · intro X
      let Y : ahat := ⟨r.symm (X : GroupLieAlgebra I G), by
        change d (r.symm (X : GroupLieAlgebra I G)) ∈ u.range
        have he : d (r.symm (X : GroupLieAlgebra I G)) = (X : GroupLieAlgebra I G) :=
          (hr _).symm.trans (r.apply_symm_apply _)
        exact he.symm ▸ X.property⟩
      refine ⟨Y, Subtype.ext ?_⟩
      change d (r.symm (X : GroupLieAlgebra I G)) = (X : GroupLieAlgebra I G)
      exact (hr _).symm.trans (r.apply_symm_apply _)
  let eF := LinearEquiv.ofBijective F hFb
  let eA : ahat ≃ₗ[ℝ] V T := eF.trans (eU.symm.toLinearEquiv.trans c.toLinearEquiv)
  have heA (X : ahat) : d (X : GroupLieAlgebra Ihat Ghat) = u (c.symm (eA X)) := by
    have h := congrArg (fun Y : u.range ↦ (Y : GroupLieAlgebra I G))
      (eU.apply_symm_apply (F X))
    change u (eU.symm (F X)) = d (X : GroupLieAlgebra Ihat Ghat) at h
    change d (X : GroupLieAlgebra Ihat Ghat) = u (c.symm (c (eU.symm (F X))))
    rw [c.symm_apply_apply]
    exact h.symm
  let transport : Multiplicative (V T) →* Multiplicative ahat := {
    toFun := fun X ↦ Multiplicative.ofAdd (eA.symm X.toAdd)
    map_one' := congrArg Multiplicative.ofAdd eA.symm.map_zero
    map_mul' := fun X Y ↦ congrArg Multiplicative.ofAdd (eA.symm.map_add X.toAdd Y.toAdd) }
  let loghat := transport.comp (logA.comp (q.subgroupComap B))
  have hlog (b : B.comap q) : eA (loghat b).toAdd = (logA (q.subgroupComap B b)).toAdd :=
    eA.apply_symm_apply _
  refine ⟨eA, loghat, a, heA, ha, hinj, hqa, hlog, ?_⟩
  intro b
  have hvector : ((loghat b).toAdd : GroupLieAlgebra Ihat Ghat) =
      r.symm (u (c.symm (logA (q.subgroupComap B b)).toAdd)) := by
    apply r.injective
    calc
      r ((loghat b).toAdd : GroupLieAlgebra Ihat Ghat) =
          d ((loghat b).toAdd : GroupLieAlgebra Ihat Ghat) := hr _
      _ = u (c.symm (eA (loghat b).toAdd)) := heA _
      _ = u (c.symm (logA (q.subgroupComap B b)).toAdd) :=
        congrArg (fun X ↦ u (c.symm X)) (hlog b)
      _ = r (r.symm (u (c.symm (logA (q.subgroupComap B b)).toAdd))) :=
        (r.apply_symm_apply _).symm
  rw [hvector]
  exact (hexp (logA (q.subgroupComap B b)).toAdd).symm

end Langlands.RealCoveringGroups
