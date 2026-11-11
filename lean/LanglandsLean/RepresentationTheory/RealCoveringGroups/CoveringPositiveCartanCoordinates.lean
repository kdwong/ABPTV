import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringLieEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponentialLocal
import Mathlib.Topology.Covering.Basic

/-!
# Coverings of the original positive Cartan in its original coordinates

The original Cartan Lie subalgebra and its original positive exponential
are sufficient. No inclusion of the full disconnected algebraic torus in
the connected base group is required. Every central Cartan direction is
retained in the inverse image under the actual covering differential.

`Multiplicative` writes an additive vector group or logarithm as a group
homomorphism. The constructions belong to the node
`unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance positiveCoordinatesRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {Ehat Hhat E H Ghat G V : Type*}
  [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat] [CompleteSpace Ehat]
  [FiniteDimensional ℝ Ehat] [TopologicalSpace Hhat]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (Ihat : ModelWithCorners ℝ Ehat Hhat) (I : ModelWithCorners ℝ E H)
  [Group Ghat] [TopologicalSpace Ghat] [ChartedSpace Hhat Ghat] [LieGroup Ihat ∞ Ghat]
  [BoundarylessManifold Ihat Ghat] [T2Space Ghat]
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Lift the original positive exponential in the given original Cartan
coordinates by the inverse of the actual covering differential.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_lifted_positiveCartan_exponential
    (q : Ghat →* G) (hq : IsCoveringMap (q : Ghat → G))
    (hd : IsLocalDiffeomorph Ihat I ∞ q)
    (a : LieSubalgebra ℝ (GroupLieAlgebra I G)) (c : a ≃ₗ[ℝ] V)
    (positive : Multiplicative V →* G) (hinj : Function.Injective positive)
    (hexp : ∀ X : V, positive (Multiplicative.ofAdd X) =
      lieGroupExp (I := I) (c.symm X : GroupLieAlgebra I G)) :
    ∃ (r : GroupLieAlgebra Ihat Ghat ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G)
      (positiveHat : Multiplicative V →* Ghat),
      (∀ X, r X = LieGroups.homLieDifferential (I := Ihat) (J := I) q X) ∧
      ContMDiff 𝓘(ℝ, V) Ihat ∞ (fun X ↦ positiveHat (Multiplicative.ofAdd X)) ∧
      Function.Injective positiveHat ∧
      (∀ X, q (positiveHat X) = positive X) ∧
      (∀ X : V, positiveHat (Multiplicative.ofAdd X) = lieGroupExp (I := Ihat)
        (r.symm (c.symm X : GroupLieAlgebra I G))) ∧
      ∀ f : V → Ghat, Continuous f → f 0 = 1 →
        (∀ X, q (f X) = positive (Multiplicative.ofAdd X)) →
        f = fun X ↦ positiveHat (Multiplicative.ofAdd X) := by
  let : IsTopologicalGroup Ghat := topologicalGroup_of_lieGroup Ihat ∞
  obtain ⟨r, _, hr, _, _⟩ := exists_real_complex_lieEquiv_of_localDiffeomorph Ihat I q hd
  let v : V →ₗ[ℝ] GroupLieAlgebra Ihat Ghat :=
    r.symm.toLinearMap.comp (a.toSubmodule.subtype.comp c.symm.toLinearMap)
  let chat := LieGroups.lieAlgebraModelEquiv (I := Ihat) (G := Ghat)
  let L : V →L[ℝ] Ehat := (chat.toLinearMap.comp v).toContinuousLinearMap
  let f (X : V) := lieGroupExp (I := Ihat) (v X)
  have hf : ContMDiff 𝓘(ℝ, V) Ihat ∞ f := by
    have he : ContMDiff 𝓘(ℝ, Ehat) Ihat ∞
        (fun Y : Ehat ↦ lieGroupExp (I := Ihat) (chat.symm Y)) := by
      simpa only [lieGroupExp_eq_lieExp] using
        (LieGroups.lieExp_contMDiff_model (I := Ihat) (G := Ghat))
    have heq : (fun X ↦ lieGroupExp (I := Ihat) (chat.symm (L X))) = f := by
      funext X
      exact congrArg (lieGroupExp (I := Ihat) (G := Ghat)) (chat.symm_apply_apply (v X))
    rw [← heq]
    exact he.comp L.contMDiff
  have hf0 : f 0 = 1 := by simp only [f, map_zero, lieGroupExp_zero]
  have hproj (X : V) : q (f X) = positive (Multiplicative.ofAdd X) := by
    have hqexp : q (f X) = lieGroupExp (I := I)
        (LieGroups.homLieDifferential (I := Ihat) (J := I) q (v X)) :=
      lieGroupExp_naturality q hd.contMDiff (v X)
    have hv : LieGroups.homLieDifferential (I := Ihat) (J := I) q (v X) =
        (c.symm X : GroupLieAlgebra I G) :=
      (hr (v X)).symm.trans (r.apply_symm_apply _)
    exact hqexp.trans ((congrArg (lieGroupExp (I := I) (G := G)) hv).trans (hexp X).symm)
  have hadd (X Y : V) : f (X + Y) = f X * f Y := by
    have he := hq.eq_of_comp_eq
      (g₁ := fun z : V × V ↦ f (z.1 + z.2))
      (g₂ := fun z : V × V ↦ f z.1 * f z.2)
      (hf.continuous.comp (continuous_fst.add continuous_snd))
      ((hf.continuous.comp continuous_fst).mul (hf.continuous.comp continuous_snd))
      (by
        funext z
        simp only [Function.comp_apply, map_mul, hproj]
        exact positive.map_mul (Multiplicative.ofAdd z.1) (Multiplicative.ofAdd z.2))
      (0, 0) (by simp only [zero_add, hf0, one_mul])
    exact congrFun he (X, Y)
  let positiveHat : Multiplicative V →* Ghat := {
    toFun := fun X ↦ f X.toAdd
    map_one' := hf0
    map_mul' := fun X Y ↦ hadd X.toAdd Y.toAdd }
  have hhatinj : Function.Injective positiveHat := by
    intro X Y hxy
    apply hinj
    exact (hproj X.toAdd).symm.trans ((congrArg q hxy).trans (hproj Y.toAdd))
  refine ⟨r, positiveHat, hr, hf, hhatinj, fun X ↦ hproj X.toAdd,
    fun _ ↦ rfl, ?_⟩
  intro g hg hg0 hgp
  exact hq.eq_of_comp_eq hg hf.continuous
    (by funext X; exact (hgp X).trans (hproj X).symm) 0 (hg0.trans hf0.symm)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The original positive Cartan coordinates give a logarithm in the
actual inverse-image Cartan, with its ambient exponential identity.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_covering_positiveCartan_logarithm
    (q : Ghat →* G) (hq : IsCoveringMap (q : Ghat → G))
    (hd : IsLocalDiffeomorph Ihat I ∞ q)
    (a : LieSubalgebra ℝ (GroupLieAlgebra I G)) (c : a ≃ₗ[ℝ] V)
    (positive : Multiplicative V →* G) (hinj : Function.Injective positive)
    (hexp : ∀ X : V, positive (Multiplicative.ofAdd X) =
      lieGroupExp (I := I) (c.symm X : GroupLieAlgebra I G))
    (B : Subgroup G) (logA : B →* Multiplicative V) :
    let d := LieGroups.homLieHom (I := Ihat) (J := I) q hd.contMDiff
    let ahat := a.comap d
    ∃ (eA : ahat ≃ₗ[ℝ] V) (loghat : B.comap q →* Multiplicative ahat)
      (positiveHat : Multiplicative V →* Ghat),
      (∀ X : ahat, d (X : GroupLieAlgebra Ihat Ghat) =
        (c.symm (eA X) : GroupLieAlgebra I G)) ∧
      ContMDiff 𝓘(ℝ, V) Ihat ∞ (fun X ↦ positiveHat (Multiplicative.ofAdd X)) ∧
      Function.Injective positiveHat ∧
      (∀ X, q (positiveHat X) = positive X) ∧
      (∀ b, eA (loghat b).toAdd = (logA (q.subgroupComap B b)).toAdd) ∧
      ∀ b, lieGroupExp (I := Ihat) ((loghat b).toAdd : GroupLieAlgebra Ihat Ghat) =
        positiveHat (logA (q.subgroupComap B b)) := by
  dsimp only
  let d := LieGroups.homLieHom (I := Ihat) (J := I) q hd.contMDiff
  let ahat := a.comap d
  obtain ⟨r, positiveHat, hr, hs, hi, hp, he, _⟩ :=
    exists_lifted_positiveCartan_exponential Ihat I q hq hd a c positive hinj hexp
  let F : ahat →ₗ[ℝ] a := {
    toFun := fun X ↦ ⟨d (X : GroupLieAlgebra Ihat Ghat), X.property⟩
    map_add' := fun X Y ↦ Subtype.ext (d.map_add X Y)
    map_smul' := fun t X ↦ Subtype.ext (d.map_smul t X) }
  have hF : Function.Bijective F := by
    constructor
    · intro X Y hxy
      apply Subtype.ext
      apply r.injective
      exact (hr X).trans ((congrArg Subtype.val hxy).trans (hr Y).symm)
    · intro X
      have hdx : d (r.symm (X : GroupLieAlgebra I G)) = (X : GroupLieAlgebra I G) :=
        (hr _).symm.trans (r.apply_symm_apply _)
      refine ⟨⟨r.symm (X : GroupLieAlgebra I G), ?_⟩, Subtype.ext hdx⟩
      change d (r.symm (X : GroupLieAlgebra I G)) ∈ a
      rw [hdx]
      exact X.property
  let eA : ahat ≃ₗ[ℝ] V := (LinearEquiv.ofBijective F hF).trans c
  have heA (X : ahat) : d (X : GroupLieAlgebra Ihat Ghat) =
      (c.symm (eA X) : GroupLieAlgebra I G) := by
    exact (congrArg (fun Y : a ↦ (Y : GroupLieAlgebra I G))
      (c.symm_apply_apply (F X))).symm
  let transport : Multiplicative V →* Multiplicative ahat := {
    toFun := fun X ↦ Multiplicative.ofAdd (eA.symm X.toAdd)
    map_one' := congrArg Multiplicative.ofAdd eA.symm.map_zero
    map_mul' := fun X Y ↦ congrArg Multiplicative.ofAdd (eA.symm.map_add X.toAdd Y.toAdd) }
  let loghat := transport.comp (logA.comp (q.subgroupComap B))
  have hlog (b : B.comap q) : eA (loghat b).toAdd = (logA (q.subgroupComap B b)).toAdd :=
    eA.apply_symm_apply _
  refine ⟨eA, loghat, positiveHat, heA, hs, hi, hp, hlog, ?_⟩
  intro b
  have hv : ((loghat b).toAdd : GroupLieAlgebra Ihat Ghat) =
      r.symm (c.symm (logA (q.subgroupComap B b)).toAdd : GroupLieAlgebra I G) := by
    apply r.injective
    calc
      r ((loghat b).toAdd : GroupLieAlgebra Ihat Ghat) =
          d ((loghat b).toAdd : GroupLieAlgebra Ihat Ghat) := hr _
      _ = (c.symm (eA (loghat b).toAdd) : GroupLieAlgebra I G) := heA _
      _ = (c.symm (logA (q.subgroupComap B b)).toAdd : GroupLieAlgebra I G) := by
        rw [hlog]
      _ = r (r.symm
          (c.symm (logA (q.subgroupComap B b)).toAdd : GroupLieAlgebra I G)) :=
        (r.apply_symm_apply _).symm
  rw [hv]
  exact (he (logA (q.subgroupComap B b)).toAdd).symm

end Langlands.RealCoveringGroups
