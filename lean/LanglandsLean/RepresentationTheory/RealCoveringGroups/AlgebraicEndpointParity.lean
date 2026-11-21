import LanglandsLean.RepresentationTheory.RealCoveringGroups.ProjectedCartanSignGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoverRotationMonodromy
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverDifference
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootFamilyCoverComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AffineCorootComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanFiniteness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoverConnectedness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexNormalizerRootLinearAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringCartanEndpointGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedMetaplecticEndpoint
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalWeylInvariance
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SemisimpleRootNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanRank
import Mathlib.Algebra.Lie.Weights.IsSimple
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.RootSystem.BaseExists

/-! # Cartan parity for the original algebraic root endpoints -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ

local instance endpointParityOver (X : Grp (Over (Spec R))) : X.X.left.Over (Spec R) := ⟨X.X.hom⟩
local instance endpointParityGrpObj (X : Grp (Over (Spec R))) : GrpObj (X.X.left.asOver (Spec R)) := X.grp
local instance endpointParitySmooth (X : Grp (Over (Spec R))) [h : Smooth X.X.hom] :
    Smooth (X.X.left ↘ Spec R) := h
local instance endpointParityTopology (X : Grp (Over (Spec R))) : TopologicalSpace (S ⟶ X.X) :=
  realPointsTopology X.X.left
local instance endpointParityCharts (X : Grp (Over (Spec R))) [IsAffine X.X.left] [Smooth X.X.hom] :
    ChartedSpace (Fin (realPointsDimension X.X.left) → ℝ) (S ⟶ X.X) :=
  realPointsChartedSpace X.X.left
local notation "Chart" X:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X X))) → ℝ)
local notation "Tangent" X:arg => GroupLieAlgebra (Chart X) (S ⟶ Grp.X X)
local instance endpointParityLieGroup (X : Grp (Over (Spec R))) [IsAffine X.X.left] [Smooth X.X.hom] :
    LieGroup (Chart X) ∞ (S ⟶ X.X) := realPoints_lieGroup X.X.left
local instance endpointParitySmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance endpointParityHausdorff (X : Grp (Over (Spec R))) [IsAffine X.X.left] :
    T2Space (S ⟶ X.X) := realPoints_t2Space X.X.left
local instance endpointParityFiniteDimensional (X : Grp (Over (Spec R))) [IsAffine X.X.left] [Smooth X.X.hom] :
    FiniteDimensional ℝ (Tangent X) := by
  change FiniteDimensional ℝ (Fin (realPointsDimension X.X.left) → ℝ)
  infer_instance
local instance endpointParityAlgebraicGroup (X : Grp (Over (Spec R))) [IsAffine X.X.left] [Smooth X.X.hom] :
    IsAlgebraicGroup X.X.left (Spec R) := inferInstance

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
open scoped Classical in
/-- On the original compact Cartan, the positive adjoint signs of the
normalized compact generators are determined by an additive subgroup of
the dual of the original split Cartan Lie algebra.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem exists_addSubgroup_normalizedRootGenerator_sign_of_fixed_torus_point
    (G T : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine T.X.left] [Smooth T.X.hom]
    (j : T ⟶ G) (hT : IsSplitTorus ℝ T)
    (θ : MulAut (S ⟶ G.X)) (hθ : ContMDiff (Chart G) (Chart G) ∞ θ)
    (hθi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (Tangent G)]
    (e : Tangent T ≃ₗ[ℝ] a)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent G)
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = mulAutDifferential θ hθ hθi (φ α X))
    (χ : a.root → CharacterGroup R T)
    (hχ : letI : j.hom.hom.left.IsOver (Spec R) := ⟨Over.w j.hom.hom⟩
      ∀ α, IsAlgebraicAdjointWeight G.X.left T.X.left j.hom.hom.left (χ α) (φ α sl2E))
    (hχd : ∀ α v, characterTangentFunctional T (χ α) v = α.1 (e v))
    (x : S ⟶ T.X) (hx : x ^ 2 = 1) (hm : θ (x ≫ j.hom.hom) = x ≫ j.hom.hom) :
    ∃ U : AddSubgroup (Module.Dual ℝ a), ∀ α : a.root,
      LieGroups.lieAdjoint (I := Chart G) (x ≫ j.hom.hom) (normalizedRootGenerator (φ α)) =
        if (α.1 : Module.Dual ℝ a) ∈ U then normalizedRootGenerator (φ α)
        else -normalizedRootGenerator (φ α) := by
  classical
  let : Smooth (T.X.left ↘ Spec R) := ‹Smooth T.X.hom›
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let j₀ := j.hom.hom.left
  let : j₀.IsOver (Spec R) := ⟨Over.w j.hom.hom⟩
  let : IsMonHom (j₀.asOver (Spec R)) := inferInstanceAs (IsMonHom j.hom.hom)
  let m := x ≫ j.hom.hom
  let A := LieGroups.lieAdjoint (I := Chart G) m
  let τ := mulAutDifferential θ hθ hθi
  have hcomm (Y : Tangent G) : τ (A Y) = A (τ Y) := by
    change LieGroups.homLieDifferential (I := Chart G) (J := Chart G) θ.toMonoidHom
      (LieGroups.lieAdjoint (I := Chart G) m Y) = _
    rw [LieGroups.homLieDifferential_adjoint θ.toMonoidHom hθ m Y]
    change LieGroups.lieAdjoint (I := Chart G) (θ m) (τ Y) = _
    rw [show θ m = m from hm]
  obtain ⟨V, hV⟩ := exists_addSubgroup_characterTangentFunctional_trivial T hT x
  let d : Module.Dual ℝ a →+ Module.Dual ℝ (Tangent T) := e.dualMap.toAddMonoidHom
  refine ⟨V.comap d, fun α ↦ ?_⟩
  have hd : d (α.1 : Module.Dual ℝ a) = characterTangentFunctional T (χ α) := by
    apply LinearMap.ext
    exact fun v ↦ (hχd α v).symm
  have hmem : (α.1 : Module.Dual ℝ a) ∈ V.comap d ↔ characterRealUnit (χ α) x = 1 := by
    change d (α.1 : Module.Dual ℝ a) ∈ V ↔ _
    rw [hd, hV]
  let u := characterRealUnitHom T (χ α)
  have hu : (u x : ℝ) ^ 2 = 1 := by
    have h := congrArg u hx
    rw [map_pow, map_one] at h
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val h
  have hweight : A (φ α sl2E) = (u x : ℝ) • φ α sl2E :=
    (lieAdjoint_weight_iff_dualNumber_conjugation G.X.left T.X.left j₀ hT (χ α)
      (φ α sl2E)).mpr (hχ α) x
  have hF : τ (φ α sl2E) = -(φ α sl2F) := by
    simpa only [sl2NegativeTranspose_E, map_neg] using (hτ α sl2E).symm
  have hJ : normalizedRootGenerator (φ α) = φ α sl2E + τ (φ α sl2E) := by
    rw [hF, normalizedRootGenerator_eq, sub_eq_add_neg]
  change A (normalizedRootGenerator (φ α)) = _
  have hs : A (normalizedRootGenerator (φ α)) = (u x : ℝ) • normalizedRootGenerator (φ α) := by
    rw [hJ, map_add, ← hcomm, hweight, map_smul, smul_add]
  rw [hs]
  rcases sq_eq_one_iff.mp hu with h | h
  · rw [h, one_smul, if_pos (hmem.mpr (Units.ext h))]
  · rw [h, neg_one_smul, if_neg]
    intro hU
    have h₁ : (u x : ℝ) = 1 := congrArg Units.val (hmem.mp hU)
    linarith

variable (G T : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [IsAffine T.X.left] [Smooth T.X.hom] [IsKilling ℝ (Tangent G)]
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) E}
  {B K M : Subgroup (S ⟶ G.X)} {θ : MulAut (S ⟶ G.X)}
  {hθ : ContMDiff (Chart G) (Chart G) ∞ θ} {hθi : ContMDiff (Chart G) (Chart G) ∞ θ.symm}
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK (C.preimage K)]
  [LieGroup IK ∞ (C.preimage K)] [CompactSpace (C.preimage K)]
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA] [TopologicalSpace HA]
  {IA : ModelWithCorners ℝ EA HA} [ChartedSpace HA (borelThetaIntersection θ B)]
  [LieGroup IA ∞ (borelThetaIntersection θ B)]
  {a : LieSubalgebra ℝ (Tangent G)} [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (Tangent G)]
  {φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent G}
  {rot : a.root → ℝ → C.preimage K}

set_option backward.isDefEq.respectTransparency false in
omit [IsTopologicalGroup E] in
private theorem mfderiv_cocharacter_comp_eq_normalizedRootHom_H
    (j : T ⟶ G) (e : Tangent T ≃ₗ[ℝ] a)
    (he : let J : (S ⟶ T.X) →* (S ⟶ G.X) := ((yonedaGrp.map j).app (op S)).hom
      ∀ v, (e v : Tangent G) = LieGroups.homLieDifferential (I := Chart T) (J := Chart G) J v)
    (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA) C B K M θ hθ hθi a φ rot)
    (ha : ∀ v : a, mulAutDifferential θ hθ hθi (v : Tangent G) = -(v : Tangent G))
    (β : a.root) (c : CocharacterGroup R T)
    (hcd : e (mfderiv 𝓘(ℝ, ℝ) (Chart T) (cocharacterRealMap c) (1 : ℝˣ) (1 : ℝ)) =
      IsKilling.coroot β.1) :
    mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c ≫ j)) (1 : ℝˣ) (1 : ℝ) =
      φ β sl2H := by
  let : Smooth (T.X.left ↘ Spec R) := ‹Smooth T.X.hom›
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let : TopologicalSpace (points ℝ T.X.left ℝ) := realPointsTopology T.X.left
  let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
  let : ChartedSpace (Fin (realPointsDimension T.X.left) → ℝ) (points ℝ T.X.left ℝ) :=
    realPointsChartedSpace T.X.left
  let : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (points ℝ G.X.left ℝ) :=
    realPointsChartedSpace G.X.left
  let : LieGroup (Chart T) ∞ (points ℝ T.X.left ℝ) := realPoints_lieGroup T.X.left
  let : LieGroup (Chart G) ∞ (points ℝ G.X.left ℝ) := realPoints_lieGroup G.X.left
  let j₀ := j.hom.hom.left
  let : j₀.IsOver (Spec R) := ⟨Over.w j.hom.hom⟩
  let : IsMonHom (j₀.asOver (Spec R)) := inferInstanceAs (IsMonHom j.hom.hom)
  let J : (S ⟶ T.X) →* (S ⟶ G.X) := ((yonedaGrp.map j).app (op S)).hom
  have hJ : ContMDiff (Chart T) (Chart G) ∞ J := contMDiff_realPointsMap T.X.left j₀
  have hc : ContMDiff 𝓘(ℝ, ℝ) (Chart T) ∞ (cocharacterRealMap c) :=
    contMDiff_cocharacterRealMap T.X.left c
  have hdiff := mfderiv_comp_apply_of_eq (1 : ℝˣ)
    (hJ.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
    (map_one (cocharacterRealMap c)) (1 : ℝ)
  let d := mfderiv 𝓘(ℝ, ℝ) (Chart T) (cocharacterRealMap c) (1 : ℝˣ) (1 : ℝ)
  change mfderiv 𝓘(ℝ, ℝ) (Chart G) (J ∘ cocharacterRealMap c) (1 : ℝˣ) (1 : ℝ) = _
  rw [hdiff]
  change LieGroups.homLieDifferential (I := Chart T) (J := Chart G) J d = _
  rw [← he, hcd]
  exact (normalizedRootHom_H_eq_coroot a _ θ hθ hθi ha (hR.2.2.2.2.2 β).1).symm

omit [IsTopologicalGroup E] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A prescribed endpoint has nonidentity central projection if its coroot
pairs evenly with every root and oddly with some character of the original
split torus. The even pairings are those of the Lie root system and the
odd pairing is with the actual algebraic cocharacter.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem proj_prescribedRootElements_mem_center_and_ne_one_of_pairing
    [ConnectedSpace E]
    (j : T ⟶ G) (hj : IsClosedImmersion j.hom.hom.left) (hT : IsSplitTorus ℝ T)
    (e : Tangent T ≃ₗ[ℝ] a)
    (he : let J : (S ⟶ T.X) →* (S ⟶ G.X) := ((yonedaGrp.map j).app (op S)).hom
      ∀ v, (e v : Tangent G) = LieGroups.homLieDifferential (I := Chart T) (J := Chart G) J v)
    (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA) C B K M θ hθ hθi a φ rot)
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (ha : ∀ v : a, mulAutDifferential θ hθ hθi (v : Tangent G) = -(v : Tangent G))
    (β : a.root) (c : CocharacterGroup R T)
    (hcd : e (mfderiv 𝓘(ℝ, ℝ) (Chart T) (cocharacterRealMap c) (1 : ℝˣ) (1 : ℝ)) =
      IsKilling.coroot β.1)
    (χ : a.root → CharacterGroup R T)
    (hχall : let : j.hom.hom.left.IsOver (Spec R) := ⟨Over.w j.hom.hom⟩
      ∀ ξ : CharacterGroup R T, ξ ≠ (0 : T ⟶ 𝔾ₘ R) →
        (∃ X : Tangent G, X ≠ 0 ∧
          IsAlgebraicAdjointWeight G.X.left T.X.left j.hom.hom.left ξ X) →
        ∃ α, χ α = ξ)
    (hχd : ∀ α v, characterTangentFunctional T (χ α) v = α.1 (e v))
    (heven : ∀ α, Even ((IsKilling.rootSystem a).pairingIn ℤ α β))
    (ξ : CharacterGroup R T) (n : ℤ) (hn : Odd n)
    (hξ : c.hom.hom ≫ ξ.hom.hom = (𝟙 (multiplicativeGroup R)) ^ n)
    (f : RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ f)
    (hdf : ∀ v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) f 1 v = φ β (sl2TangentLieEquiv v)) :
    let x := C.proj (prescribedRootElements hR β : E)
    x ∈ Subgroup.center (S ⟶ G.X) ∧ x ≠ 1 := by
  have hconnected : @ConnectedSpace (S ⟶ G.X) (realPointsTopology G.X.left) :=
    C.surjective.connectedSpace hp.continuous
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let : Smooth (T.X.left ↘ Spec R) := ‹Smooth T.X.hom›
  let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
  let : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (points ℝ G.X.left ℝ) :=
    realPointsChartedSpace G.X.left
  let : LieGroup (Chart G) ∞ (points ℝ G.X.left ℝ) := realPoints_lieGroup G.X.left
  let : ConnectedSpace (points ℝ G.X.left ℝ) := hconnected
  let j₀ := j.hom.hom.left
  let : IsClosedImmersion j₀ := hj
  let : j₀.IsOver (Spec R) := ⟨Over.w j.hom.hom⟩
  let : IsMonHom (j₀.asOver (Spec R)) := inferInstanceAs (IsMonHom j.hom.hom)
  let J : (S ⟶ T.X) →* (S ⟶ G.X) := ((yonedaGrp.map j).app (op S)).hom
  have hdc := mfderiv_cocharacter_comp_eq_normalizedRootHom_H G T j e he hR ha β c hcd
  have hm : C.proj (prescribedRootElements hR β : E) = J (cocharacterRealMap c (-1)) := by
    have h := (hR.2.2.2.2.2 β).2.1.project_pi_eq_map_neg_one
      (hR.2.2.2.2.2 β).1.1 f hf hdf
    change C.proj (prescribedRootElements hR β : E) = f (-1) at h
    exact h.trans (map_neg_one_eq_cocharacter_of_differential G.X.left (c ≫ j) (φ β) f hf hdf hdc)
  dsimp only
  rw [hm]
  change realPointsMap j₀ (cocharacterRealMap c (-1)) ∈ Subgroup.center (points ℝ G.X.left ℝ) ∧
    realPointsMap j₀ (cocharacterRealMap c (-1)) ≠ 1
  apply realPointsMap_cocharacter_neg_one_central_ne_one G.X.left T.X.left j₀ hT c ?_ ξ n hn hξ
  intro ψ hψ X hX hweight
  obtain ⟨α, rfl⟩ := hχall ψ hψ ⟨X, hX, hweight⟩
  let P := IsKilling.rootSystem a
  refine ⟨P.pairingIn ℤ α β, heven α, ?_⟩
  apply character_cocharacter_pair_eq_zpow_of_differential T (χ α) c
  let d := mfderiv 𝓘(ℝ, ℝ) (Chart T) (cocharacterRealMap c) (1 : ℝˣ) (1 : ℝ)
  change mfderiv (Chart T) 𝓘(ℝ, ℝ) (characterRealUnit (χ α)) 1 d = (P.pairingIn ℤ α β : ℝ)
  rw [← characterRealValue_mvfderiv_eq_mfderiv T (χ α) d]
  change characterTangentFunctional T (χ α) d = (P.pairingIn ℤ α β : ℝ)
  rw [hχd, hcd]
  exact (P.algebraMap_pairingIn ℤ α β).symm

set_option maxHeartbeats 2300000 in
set_option backward.isDefEq.respectTransparency false in
private theorem prescribedRootElements_pairing_and_upperWeight
    (j : T ⟶ G) (hT : IsSplitTorus ℝ T)
    (e : Tangent T ≃ₗ[ℝ] a)
    (he : let J : (S ⟶ T.X) →* (S ⟶ G.X) := ((yonedaGrp.map j).app (op S)).hom
      ∀ v, (e v : Tangent G) = LieGroups.homLieDifferential (I := Chart T) (J := Chart G) J v)
    (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA) C B K M θ hθ hθi a φ rot)
    (ha : ∀ v : a, mulAutDifferential θ hθ hθi (v : Tangent G) = -(v : Tangent G))
    (α β : a.root) (χ : CharacterGroup R T) (c : CocharacterGroup R T)
    (hχ : letI : j.hom.hom.left.IsOver (Spec R) := ⟨Over.w j.hom.hom⟩
      IsAlgebraicAdjointWeight G.X.left T.X.left j.hom.hom.left χ (φ α sl2E))
    (hχd : ∀ v, characterTangentFunctional T χ v = α.1 (e v))
    (hcd : e (mfderiv 𝓘(ℝ, ℝ) (Chart T) (cocharacterRealMap c) (1 : ℝˣ) (1 : ℝ)) =
      IsKilling.coroot β.1)
    (f : RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ f)
    (hdf : ∀ v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) f 1 v = φ β (sl2TangentLieEquiv v)) :
    let n := (IsKilling.rootSystem a).pairingIn ℤ α β
    c.hom.hom ≫ χ.hom.hom = (𝟙 (multiplicativeGroup R)) ^ n ∧
      LieGroups.lieAdjoint (I := Chart G) (C.proj (prescribedRootElements hR β : E))
        (φ α sl2E) = (characterRealUnit χ (cocharacterRealMap c (-1)) : ℝ) • φ α sl2E := by
  classical
  let : Smooth (T.X.left ↘ Spec R) := ‹Smooth T.X.hom›
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let : TopologicalSpace (points ℝ T.X.left ℝ) := realPointsTopology T.X.left
  let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
  let : ChartedSpace (Fin (realPointsDimension T.X.left) → ℝ) (points ℝ T.X.left ℝ) :=
    realPointsChartedSpace T.X.left
  let : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (points ℝ G.X.left ℝ) :=
    realPointsChartedSpace G.X.left
  let : LieGroup (Chart T) ∞ (points ℝ T.X.left ℝ) := realPoints_lieGroup T.X.left
  let : LieGroup (Chart G) ∞ (points ℝ G.X.left ℝ) := realPoints_lieGroup G.X.left
  let P := IsKilling.rootSystem a
  let n := P.pairingIn ℤ α β
  let d := mfderiv 𝓘(ℝ, ℝ) (Chart T) (cocharacterRealMap c) (1 : ℝˣ) (1 : ℝ)
  have hn : c.hom.hom ≫ χ.hom.hom = (𝟙 (multiplicativeGroup R)) ^ n := by
    apply character_cocharacter_pair_eq_zpow_of_differential T χ c
    change mfderiv (Chart T) 𝓘(ℝ, ℝ) (characterRealUnit χ) 1 d = (n : ℝ)
    rw [← characterRealValue_mvfderiv_eq_mfderiv T χ d]
    change characterTangentFunctional T χ d = (n : ℝ)
    rw [hχd, hcd]
    exact (P.algebraMap_pairingIn ℤ α β).symm
  let j₀ := j.hom.hom.left
  let : j₀.IsOver (Spec R) := ⟨Over.w j.hom.hom⟩
  let : IsMonHom (j₀.asOver (Spec R)) := inferInstanceAs (IsMonHom j.hom.hom)
  let J : (S ⟶ T.X) →* (S ⟶ G.X) := ((yonedaGrp.map j).app (op S)).hom
  have hdc := mfderiv_cocharacter_comp_eq_normalizedRootHom_H G T j e he hR ha β c hcd
  have hm : C.proj (prescribedRootElements hR β : E) = J (cocharacterRealMap c (-1)) := by
    have h := (hR.2.2.2.2.2 β).2.1.project_pi_eq_map_neg_one
      (hR.2.2.2.2.2 β).1.1 f hf hdf
    change C.proj (prescribedRootElements hR β : E) = f (-1) at h
    exact h.trans (map_neg_one_eq_cocharacter_of_differential G.X.left (c ≫ j) (φ β) f hf hdf hdc)
  refine ⟨hn, ?_⟩
  rw [hm]
  exact (lieAdjoint_weight_iff_dualNumber_conjugation G.X.left T.X.left j₀ hT χ
    (φ α sl2E)).mpr hχ (cocharacterRealMap c (-1))

open scoped Classical in
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The action on a normalized compact generator of the projected root endpoint
has the sign of the corresponding integral Cartan pairing.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem lieAdjoint_prescribedRootElement_eq_ite_pairingIn
    (j : T ⟶ G) (hT : IsSplitTorus ℝ T)
    (e : Tangent T ≃ₗ[ℝ] a)
    (he : let J : (S ⟶ T.X) →* (S ⟶ G.X) := ((yonedaGrp.map j).app (op S)).hom
      ∀ v, (e v : Tangent G) = LieGroups.homLieDifferential (I := Chart T) (J := Chart G) J v)
    (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA) C B K M θ hθ hθi a φ rot)
    (ha : ∀ v : a, mulAutDifferential θ hθ hθi (v : Tangent G) = -(v : Tangent G))
    (α β : a.root) (χ : CharacterGroup R T) (c : CocharacterGroup R T)
    (hχ : letI : j.hom.hom.left.IsOver (Spec R) := ⟨Over.w j.hom.hom⟩
      IsAlgebraicAdjointWeight G.X.left T.X.left j.hom.hom.left χ (φ α sl2E))
    (hχd : ∀ v, characterTangentFunctional T χ v = α.1 (e v))
    (hcd : e (mfderiv 𝓘(ℝ, ℝ) (Chart T) (cocharacterRealMap c) (1 : ℝˣ) (1 : ℝ)) =
      IsKilling.coroot β.1)
    (f : RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ f)
    (hdf : ∀ v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) f 1 v = φ β (sl2TangentLieEquiv v)) :
    LieGroups.lieAdjoint (I := Chart G) (C.proj (prescribedRootElements hR β : E))
      (normalizedRootGenerator (φ α)) =
      if Even ((IsKilling.rootSystem a).pairingIn ℤ α β)
      then normalizedRootGenerator (φ α) else -normalizedRootGenerator (φ α) := by
  let n := (IsKilling.rootSystem a).pairingIn ℤ α β
  obtain ⟨hn, hweight⟩ :=
    prescribedRootElements_pairing_and_upperWeight G T j hT e he hR ha α β χ c hχ hχd hcd f hf hdf
  have hv := normalizedRootGenerator_lieAdjoint_eq_smul_of_upper_root hR
    (prescribedRootElements hR β) α (characterRealUnit χ (cocharacterRealMap c (-1)) : ℝ) hweight
  rw [hv, characterRealUnit_cocharacterRealMap_of_eq_zpow χ c n hn]
  rcases Int.even_or_odd n with heven | hodd
  · rw [heven.neg_one_zpow, if_pos heven]
    exact one_smul _ _
  · rw [hodd.neg_one_zpow, if_neg (Int.not_even_iff_odd.mpr hodd)]
    exact neg_one_smul _ _

set_option maxHeartbeats 2300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Conjugation of the prescribed lifted endpoints has the parity of the
corresponding Cartan integer, in every root-system type. The character and
cocharacter are compared with their Lie root and coroot by differentiation.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem prescribedRootElements_conj_eq_ite_pairingIn
    (j : T ⟶ G) (hT : IsSplitTorus ℝ T)
    (e : Tangent T ≃ₗ[ℝ] a)
    (he : let J : (S ⟶ T.X) →* (S ⟶ G.X) := ((yonedaGrp.map j).app (op S)).hom
      ∀ v, (e v : Tangent G) = LieGroups.homLieDifferential (I := Chart T) (J := Chart G) J v)
    (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA) C B K M θ hθ hθi a φ rot)
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hi : ContMDiff IK (Chart G) ∞ (C.proj.comp (C.preimage K).subtype))
    (ha : ∀ v : a, mulAutDifferential θ hθ hθi (v : Tangent G) = -(v : Tangent G))
    (α β : a.root) (χ : CharacterGroup R T) (c : CocharacterGroup R T)
    (hχ : letI : j.hom.hom.left.IsOver (Spec R) := ⟨Over.w j.hom.hom⟩
      IsAlgebraicAdjointWeight G.X.left T.X.left j.hom.hom.left χ (φ α sl2E))
    (hχd : ∀ v, characterTangentFunctional T χ v = α.1 (e v))
    (hcd : e (mfderiv 𝓘(ℝ, ℝ) (Chart T) (cocharacterRealMap c) (1 : ℝˣ) (1 : ℝ)) =
      IsKilling.coroot β.1)
    (f : RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ f)
    (hdf : ∀ v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) f 1 v = φ β (sl2TangentLieEquiv v)) :
    let m := prescribedRootElements hR
    m β * m α * (m β)⁻¹ =
      if Even ((IsKilling.rootSystem a).pairingIn ℤ α β) then m α else (m α)⁻¹ := by
  classical
  obtain ⟨hn, hweight⟩ :=
    prescribedRootElements_pairing_and_upperWeight G T j hT e he hR ha α β χ c hχ hχd hcd f hf hdf
  exact prescribedRootElements_conj_eq_ite_even hR hp hi α β χ c _ hn hweight

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
open scoped Classical in
omit [IsTopologicalGroup E] in
/-- A square-one element of the original split torus acts on the compact
root generators by signs. The roots with positive sign are specified by
the differentials of the algebraic characters trivial at that element.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem exists_addSubgroup_normalizedRootGenerator_sign_of_torus_point
    (j : T ⟶ G) (hT : IsSplitTorus ℝ T) (e : Tangent T ≃ₗ[ℝ] a)
    (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA) C B K M θ hθ hθi a φ rot)
    (χ : a.root → CharacterGroup R T)
    (hχ : letI : j.hom.hom.left.IsOver (Spec R) := ⟨Over.w j.hom.hom⟩
      ∀ α, IsAlgebraicAdjointWeight G.X.left T.X.left j.hom.hom.left (χ α) (φ α sl2E))
    (hχd : ∀ α v, characterTangentFunctional T (χ α) v = α.1 (e v))
    (m : C.preimage M) (x : S ⟶ T.X) (hx : x ^ 2 = 1)
    (hm : C.proj (m : E) = x ≫ j.hom.hom) :
    ∃ U : AddSubgroup (Module.Dual ℝ a), ∀ α : a.root,
      LieGroups.lieAdjoint (I := Chart G) (C.proj (m : E)) (normalizedRootGenerator (φ α)) =
        if (IsKilling.rootSystem a).root α ∈ U then normalizedRootGenerator (φ α)
        else -normalizedRootGenerator (φ α) := by
  classical
  have hfix : θ (x ≫ j.hom.hom) = x ≫ j.hom.hom := by
    rw [← hm]
    have hm' : C.proj (m : E) ∈ compactCartanIntersection θ B := hR.2.1 ▸ m.property
    exact hm'.2
  obtain ⟨U, hU⟩ := exists_addSubgroup_normalizedRootGenerator_sign_of_fixed_torus_point
    G T j hT θ hθ hθi a e φ (fun α ↦ (hR.2.2.2.2.2 α).1.2.2.2.2.2) χ hχ hχd x hx hfix
  refine ⟨U, fun α ↦ ?_⟩
  rw [hm]
  exact hU α

local notation "K̃[" c "," t "]" =>
  RealCoveringGroup.AlgebraicDoubleCover.preimage c (cartanFixedSubgroup t)

section Generation

variable [T2Space E] [FiniteDimensional ℝ EK]
  [ChartedSpace HK K̃[C, θ]] [LieGroup IK ∞ K̃[C, θ]]
  [BoundarylessManifold IK K̃[C, θ]] [CompactSpace K̃[C, θ]] [ConnectedSpace K̃[C, θ]]
  {rotK : a.root → ℝ → K̃[C, θ]}

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The lifted coroot endpoints generate the original covering Cartan when
the normalized compact cover is connected. The root and coroot comparisons
use the original algebraic characters and cocharacters of the split Cartan.

Blueprint: unitary_shimura.covering_cartan_endpoint_generation
-/
theorem prescribedRootElements_generate_of_algebraic_cartan
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    [IsAffine (P : Grp (Over (Spec R))).X.left] [Smooth (P : Grp (Over (Spec R))).X.hom]
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
    (e : Tangent (P : Grp (Over (Spec R))) ≃ₗ[ℝ] a)
    (he : let J : (S ⟶ (P : Grp (Over (Spec R))).X) →* (S ⟶ G.X) :=
        ((yonedaGrp.map P.arrow).app (op S)).hom
      ∀ v, (e v : Tangent G) = LieGroups.homLieDifferential
        (I := Chart (P : Grp (Over (Spec R)))) (J := Chart G) J v)
    (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
      C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hθ hθi a φ rotK)
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hi : ContMDiff IK (Chart G) ∞ (C.proj.comp (K̃[C, θ]).subtype))
    (hCartan : IsCartanInvolution (mulAutDifferential θ hθ hθi))
    (ha : ∀ v : a, mulAutDifferential θ hθ hθi (v : Tangent G) = -(v : Tangent G))
    (χ : a.root → CharacterGroup R (P : Grp (Over (Spec R))))
    (hχ : letI : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
      ∀ α, IsAlgebraicAdjointWeight G.X.left (P : Grp (Over (Spec R))).X.left
        P.arrow.hom.hom.left (χ α) (φ α sl2E))
    (hχd : ∀ α v, characterTangentFunctional (P : Grp (Over (Spec R))) (χ α) v = α.1 (e v))
    (c : a.root → CocharacterGroup R (P : Grp (Over (Spec R))))
    (hcd : ∀ α, e (mfderiv 𝓘(ℝ, ℝ) (Chart (P : Grp (Over (Spec R)))) (cocharacterRealMap (c α))
      (1 : ℝˣ) (1 : ℝ)) = IsKilling.coroot α.1)
    (f : a.root → RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f α))
    (hdf : ∀ α (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f α) 1 v = φ α (sl2TangentLieEquiv v)) :
    Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤ := by
  classical
  let T : Grp (Over (Spec R)) := P
  let J : (S ⟶ T.X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let : Smooth (T.X.left ↘ Spec R) := inferInstanceAs (Smooth T.X.hom)
  let : IsAffine T.X.left := inferInstanceAs (IsAffine (P : Grp (Over (Spec R))).X.left)
  let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
  let : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (points ℝ G.X.left ℝ) :=
    realPointsChartedSpace G.X.left
  let : LieGroup (Chart G) ∞ (points ℝ G.X.left ℝ) := realPoints_lieGroup G.X.left
  let q : K̃[C, θ] → cartanFixedSubgroup θ := C.proj.subgroupComap (cartanFixedSubgroup θ)
  have hqc : Continuous q := (preimage_proj_isCoveringMap C (cartanFixedSubgroup θ) hp).continuous
  have hqs : Function.Surjective q := preimage_proj_surjective C (cartanFixedSubgroup θ)
  let : CompactSpace (cartanFixedSubgroup θ) := Function.Surjective.compactSpace hqc hqs
  obtain ⟨_, hsq⟩ := compactCartanIntersection_finite_and_sq_eq_one G P hP hT θ B hA
  obtain ⟨d, i, hclosed⟩ := exists_closedImmersion_generalLinear (k := ℝ) G.X.left
  let : IsClosedImmersion i.hom.hom.left := hclosed
  let A := Matrix (Fin d) (Fin d) ℝ
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  let ρ : (S ⟶ G.X) →* Aˣ := generalLinearRealPointHom G.X.left d i
  have hρ : ContMDiff (Chart G) 𝓘(ℝ, A) ∞ ρ := TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ
    (continuous_generalLinearRealPointHom G.X.left d i)
  have hρi := injective_generalLinearRealPointHom G.X.left d i
  have hdiag (α : a.root) (s : ℝ) : f α (sl2Diagonal s) ∈ J.range := by
    let u : ℝˣ := Units.mk0 (Real.exp s) (Real.exp_ne_zero s)
    refine ⟨cocharacterRealMap (c α) u, ?_⟩
    have hd := mfderiv_cocharacter_comp_eq_normalizedRootHom_H G T P.arrow e he hR ha α (c α) (hcd α)
    exact (map_diag2_eq_cocharacter_of_differential G.X.left (c α ≫ P.arrow) (φ α)
      (f α) (hf α) (hdf α) hd u).symm
  apply top_unique
  intro m _
  have hrange : borelThetaIntersection θ B = J.range := hA
  have hm : C.proj (m : E) ∈ J.range := by
    rw [← hrange]
    exact m.property.1
  obtain ⟨x, hx⟩ := hm
  have hx2 : x ^ 2 = 1 := by
    have : Mono P.arrow.hom.hom := inferInstanceAs (Mono ((Grp.forget _).map P.arrow))
    apply (cancel_mono P.arrow.hom.hom).mp
    change J (x ^ 2) = J 1
    rw [map_pow, map_one, hx]
    exact congrArg Subtype.val (hsq ⟨C.proj (m : E), m.property⟩)
  obtain ⟨U, hU⟩ := exists_addSubgroup_normalizedRootGenerator_sign_of_torus_point
    G T P.arrow hT e hR χ hχ hχd m x hx2 hx.symm
  apply mem_prescribedRootElementSubgroup_of_cartan_sign hR hp hi hCartan ha ρ hρ hρi f hf hdf m U hU
  intro α s
  obtain ⟨y, hy⟩ := hdiag α s
  rw [← hx, ← hy]
  exact (show Commute x y from realPoints_mul_comm T hT x y).map J

end Generation

section RootLengths

variable [LieAlgebra.IsSimple ℝ (Tangent G)] [GeometricallyConnected G.X.hom]
  [ConnectedSpace E] [T2Space E] [FiniteDimensional ℝ EK]
  [ChartedSpace HK K̃[C, θ]] [LieGroup IK ∞ K̃[C, θ]] [BoundarylessManifold IK K̃[C, θ]]
  {rotK : a.root → ℝ → K̃[C, θ]}

set_option backward.isDefEq.respectTransparency false in
/-- The order of the projected compact Cartan is at least two to the
rank of the split Lie Cartan.

Blueprint: unitary_shimura.projected_cartan_sign_generation
-/
theorem two_pow_rank_le_natCard_compactCartanIntersection
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
    [CompactSpace (cartanFixedSubgroup θ)] :
    let T := (P : Grp (Over (Spec R)))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    ∀ (e : Tangent T ≃ₗ[ℝ] a) (b : (IsKilling.rootSystem a).Base),
      2 ^ b.support.card ≤ Nat.card (compactCartanIntersection θ B) := by
  classical
  intro T _ _ _ e b
  let : Smooth (T.X.left ↘ Spec R) := ‹Smooth T.X.hom›
  have hb : b.support.card = realPointsDimension T.X.left := by
    rw [← Fintype.card_coe, ← Module.finrank_eq_card_basis b.toCoweightBasis, ← e.finrank_eq]
    exact Module.finrank_fin_fun ℝ
  obtain ⟨L, hfree, ⟨eT⟩⟩ := hT
  have hfinite : Module.Finite ℤ L := inferInstance
  have hmodule : L.obj.isModule = AddCommGroup.toIntModule (↑L : Type) := Subsingleton.elim _ _
  let : Module ℤ (↑L : Type) := AddCommGroup.toIntModule _
  let : Module.Free ℤ (↑L : Type) :=
    (congrArg (fun m ↦ @Module.Free ℤ (↑L : Type) _ _ m) hmodule).mp hfree
  let : Module.Finite ℤ (↑L : Type) :=
    (congrArg (fun m ↦ @Module.Finite ℤ (↑L : Type) _ _ m) hmodule).mp hfinite
  let bT := Module.finBasis ℤ (↑L : Type)
  have hr := realPointsDimension_le_of_splitCartan_basis T.X.left bT eT
  rw [natCard_compactCartanIntersection_eq_two_pow G P hP bT eT ϑ hϑ θ hreal B hA, hb]
  exact Nat.pow_le_pow_right (by decide) hr

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
/-- For a generating normalized root family, the projected endpoints of
the simple roots are a basis of the compact Cartan intersection as a
group of exponent dividing two.

Blueprint: unitary_shimura.projected_cartan_sign_generation
-/
theorem exists_projected_signBasis_of_splitCartan
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
    [CompactSpace (cartanFixedSubgroup θ)] [CompactSpace K̃[C, θ]] :
    let T := (P : Grp (Over (Spec R)))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    ∀ (e : Tangent T ≃ₗ[ℝ] a) (b : (IsKilling.rootSystem a).Base)
      (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
        C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hθ hθi a φ rotK)
      (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
      (hi : ContMDiff IK (Chart G) ∞ (C.proj.comp (K̃[C, θ]).subtype))
      (ha : ∀ v : a, mulAutDifferential θ hθ hθi (v : Tangent G) = -(v : Tangent G))
      (f : a.root → RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
      (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f α))
      (hdf : ∀ α (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f α) 1 v = φ α (sl2TangentLieEquiv v))
      (hgen : Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤),
      let M := compactCartanIntersection θ B
      ∃ u : Multiplicative (b.support → ZMod 2) ≃* M,
        ∀ i : b.support, u (Multiplicative.ofAdd (Pi.single i 1)) =
          (preimageCover C M).proj (prescribedRootElements hR i.val) := by
  classical
  intro T _ _ _ e b hR hp hi ha f hf hdf hgen M
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let J : (S ⟶ T.X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
  have hcomm (x y : borelThetaIntersection θ B) : Commute (x : S ⟶ G.X) (y : S ⟶ G.X) := by
    have hrange : borelThetaIntersection θ B = J.range := hA
    obtain ⟨p, hp⟩ := (show (x : S ⟶ G.X) ∈ J.range from hrange ▸ x.property)
    obtain ⟨q, hq⟩ := (show (y : S ⟶ G.X) ∈ J.range from hrange ▸ y.property)
    rw [← hp, ← hq]
    exact (show Commute p q from realPoints_mul_comm T hT p q).map J
  let : CommGroup M :=
    { (inferInstance : Group M) with
      mul_comm x y := Subtype.ext ((hcomm ⟨x, x.property.1⟩ ⟨y, y.property.1⟩).eq) }
  obtain ⟨_, hsq⟩ := compactCartanIntersection_finite_and_sq_eq_one G P hP hT θ B hA
  obtain ⟨d, i, hclosed⟩ := exists_closedImmersion_generalLinear (k := ℝ) G.X.left
  let : IsClosedImmersion i.hom.hom.left := hclosed
  let A := Matrix (Fin d) (Fin d) ℝ
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  let ρ : (S ⟶ G.X) →* Aˣ := generalLinearRealPointHom G.X.left d i
  have hρ : ContMDiff (Chart G) 𝓘(ℝ, A) ∞ ρ := TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ
    (continuous_generalLinearRealPointHom G.X.left d i)
  have hsimp : Subgroup.closure (Set.range fun i : b.support ↦ prescribedRootElements hR i.val) = ⊤ :=
    (closure_prescribedRootElements_eq_closure_simple hR hp hi ha hcomm ρ hρ
      (injective_generalLinearRealPointHom G.X.left d i) f hf hdf b).symm.trans hgen
  let p := (preimageCover C M).proj
  let m : b.support → M := fun i ↦ p (prescribedRootElements hR i.val)
  have hm : Subgroup.closure (Set.range m) = ⊤ := by
    change Subgroup.closure (Set.range (p ∘ fun i : b.support ↦ prescribedRootElements hR i.val)) = ⊤
    rw [Set.range_comp, ← MonoidHom.map_closure, hsimp]
    exact Subgroup.map_top_of_surjective p (preimageCover C M).surjective
  have hc := two_pow_rank_le_natCard_compactCartanIntersection G P hP hT ϑ hϑ hreal hA e b
  exact exists_signBasis_of_generates_and_card_le m hsq hm (by simpa only [Fintype.card_coe] using hc)


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- In a connected double cover, the square of a prescribed lifted
endpoint is nontrivial for at least one root. The roots with nontrivial
square are the long roots outside type G₂, and all roots in type G₂.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem prescribedRootElements_sq_criterion_of_algebraic_cartan
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    [IsAffine (P : Grp (Over (Spec R))).X.left] [Smooth (P : Grp (Over (Spec R))).X.hom]
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
    (e : Tangent (P : Grp (Over (Spec R))) ≃ₗ[ℝ] a)
    (he : let J : (S ⟶ (P : Grp (Over (Spec R))).X) →* (S ⟶ G.X) :=
        ((yonedaGrp.map P.arrow).app (op S)).hom
      ∀ v, (e v : Tangent G) = LieGroups.homLieDifferential
        (I := Chart (P : Grp (Over (Spec R)))) (J := Chart G) J v)
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hR : let : CompactSpace (cartanFixedSubgroup θ) :=
        cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hreal hc
      let : CompactSpace K̃[C, θ] := preimage_compactSpace C (cartanFixedSubgroup θ) hp
      IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
        C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hθ hθi a φ rotK)
    (hi : ContMDiff IK (Chart G) ∞ (C.proj.comp (K̃[C, θ]).subtype))
    (hCartan : IsCartanInvolution (mulAutDifferential θ hθ hθi))
    (ha : ∀ v : a, mulAutDifferential θ hθ hθi (v : Tangent G) = -(v : Tangent G))
    (χ : a.root → CharacterGroup R (P : Grp (Over (Spec R))))
    (hχ : letI : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
      ∀ α, IsAlgebraicAdjointWeight G.X.left (P : Grp (Over (Spec R))).X.left
        P.arrow.hom.hom.left (χ α) (φ α sl2E))
    (hχd : ∀ α v, characterTangentFunctional (P : Grp (Over (Spec R))) (χ α) v = α.1 (e v))
    (c : a.root → CocharacterGroup R (P : Grp (Over (Spec R))))
    (hcd : ∀ α, e (mfderiv 𝓘(ℝ, ℝ) (Chart (P : Grp (Over (Spec R)))) (cocharacterRealMap (c α))
      (1 : ℝˣ) (1 : ℝ)) = IsKilling.coroot α.1)
    (f : a.root → RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f α))
    (hdf : ∀ α (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f α) 1 v = φ α (sl2TangentLieEquiv v)) :
    let Q := IsKilling.rootSystem a
    let form := Q.posRootForm ℤ
    let squareNontrivial α :=
      ((rotK α Real.pi : E) ^ 2 = C.z)
    (∃ α, squareNontrivial α) ∧
      (Q.IsNotG2 → ∀ α, squareNontrivial α ↔ ∀ β, form.rootLength β ≤ form.rootLength α) ∧
      (Q.IsG2 → ∀ α, squareNontrivial α) := by
  classical
  let T : Grp (Over (Spec R)) := P
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let : Smooth (T.X.left ↘ Spec R) := inferInstanceAs (Smooth T.X.hom)
  let : IsAffine T.X.left := inferInstanceAs (IsAffine (P : Grp (Over (Spec R))).X.left)
  let : GeometricallyConnected (G.X.left ↘ Spec R) := ‹GeometricallyConnected G.X.hom›
  let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
  let : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (points ℝ G.X.left ℝ) :=
    realPointsChartedSpace G.X.left
  let : LieGroup (Chart G) ∞ (points ℝ G.X.left ℝ) := realPoints_lieGroup G.X.left
  let K₀ := cartanFixedSubgroup θ
  let M₀ := compactCartanIntersection θ B
  let : CompactSpace K₀ :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hreal hc
  let : CompactSpace K̃[C, θ] := preimage_compactSpace C K₀ hp
  let : ConnectedSpace K̃[C, θ] :=
    connectedSpace_preimage_cartanFixedSubgroup_of_compact_realForm G ϑ hϑ θ hreal hc C hp
  let : Finite M₀ := (compactCartanIntersection_finite_and_sq_eq_one G P hP hT θ B hA).1
  let : Finite (C.preimage M₀) := finite_preimage_of_finite C M₀
  have hgen := prescribedRootElements_generate_of_algebraic_cartan
    G P hP hT hA e he hR hp hi hCartan ha χ hχ hχd c hcd f hf hdf
  have hparity (α β : a.root) := prescribedRootElements_conj_eq_ite_pairingIn
    G T P.arrow hT e he hR hp hi ha α β (χ α) (c β) (hχ α) (hχd α) (hcd β)
    (f β) (hf β) (hdf β)
  let J : (S ⟶ T.X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
  have hrange : borelThetaIntersection θ B = J.range := hA
  have hcomm (x y : borelThetaIntersection θ B) : Commute (x : S ⟶ G.X) (y : S ⟶ G.X) := by
    obtain ⟨p, hp⟩ := (show (x : S ⟶ G.X) ∈ J.range from hrange ▸ x.property)
    obtain ⟨q, hq⟩ := (show (y : S ⟶ G.X) ∈ J.range from hrange ▸ y.property)
    rw [← hp, ← hq]
    exact (show Commute p q from realPoints_mul_comm T hT p q).map J
  let Q := IsKilling.rootSystem a
  let b : Q.Base := Classical.choice Q.nonempty_base
  have hb : b.support.card = realPointsDimension T.X.left := by
    rw [← Fintype.card_coe, ← Module.finrank_eq_card_basis b.toCoweightBasis, ← e.finrank_eq]
    exact Module.finrank_fin_fun ℝ
  have hsplit : IsSplitTorus ℝ T := hT
  obtain ⟨L, hfree, ⟨eT⟩⟩ := hsplit
  have hfinite : Module.Finite ℤ L := inferInstance
  have hmodule : L.obj.isModule = AddCommGroup.toIntModule (↑L : Type) := Subsingleton.elim _ _
  let : Module ℤ (↑L : Type) := AddCommGroup.toIntModule _
  let : Module.Free ℤ (↑L : Type) :=
    (congrArg (fun m ↦ @Module.Free ℤ (↑L : Type) _ _ m) hmodule).mp hfree
  let : Module.Finite ℤ (↑L : Type) :=
    (congrArg (fun m ↦ @Module.Finite ℤ (↑L : Type) _ _ m) hmodule).mp hfinite
  let bT := Module.finBasis ℤ (↑L : Type)
  have hr := realPointsDimension_le_of_splitCartan_basis T.X.left bT eT
  have hcard : 2 ^ b.support.card ≤ Nat.card M₀ := by
    rw [natCard_compactCartanIntersection_eq_two_pow G P hP bT eT ϑ hϑ θ hreal B hA, hb]
    exact Nat.pow_le_pow_right (by decide) hr
  obtain ⟨d, i, hclosed⟩ := exists_closedImmersion_generalLinear (k := ℝ) G.X.left
  let : IsClosedImmersion i.hom.hom.left := hclosed
  let A := Matrix (Fin d) (Fin d) ℝ
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  let ρ : (S ⟶ G.X) →* Aˣ := generalLinearRealPointHom G.X.left d i
  have hρ : ContMDiff (Chart G) 𝓘(ℝ, A) ∞ ρ := TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ
    (continuous_generalLinearRealPointHom G.X.left d i)
  have hρi := injective_generalLinearRealPointHom G.X.left d i
  obtain ⟨α, _, hα⟩ := exists_prescribedRootElement_sq_eq_kernel_of_generate
    hR hp hi ha hcomm ρ hρ hρi f hf hdf b hcard hgen
  obtain ⟨hlong, hG2⟩ := prescribedRootElements_sq_criterion
    (Q.posRootForm ℤ) hR hp ha ρ hρ hρi f hf hdf hparity ⟨α, hα⟩
  have hs (β : a.root) :
      prescribedRootElements hR β ^ 2 = (preimageCover C M₀).z ↔
        (rotK β Real.pi : E) ^ 2 = C.z := by
    exact ⟨congrArg Subtype.val, fun h ↦ Subtype.ext h⟩
  exact ⟨⟨α, (hs α).mp hα⟩, fun h β ↦ (hs β).symm.trans (hlong h β),
    fun h β ↦ (hs β).mp (hG2 h β)⟩

omit [ConnectedSpace E] [T2Space E] [FiniteDimensional ℝ EK]
  [BoundarylessManifold IK K̃[C, θ]] in
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- In every connected double cover of the original split group, the
full rotation has a nonclosed lift exactly at the long roots, with all
roots included in type G₂.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem rankOneRotation_monodromy_of_algebraic_cartan
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    [IsAffine (P : Grp (Over (Spec R))).X.left] [Smooth (P : Grp (Over (Spec R))).X.hom]
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
    (e : Tangent (P : Grp (Over (Spec R))) ≃ₗ[ℝ] a)
    (he : let J : (S ⟶ (P : Grp (Over (Spec R))).X) →* (S ⟶ G.X) :=
        ((yonedaGrp.map P.arrow).app (op S)).hom
      ∀ v, (e v : Tangent G) = LieGroups.homLieDifferential
        (I := Chart (P : Grp (Over (Spec R)))) (J := Chart G) J v)
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hR : let : CompactSpace (cartanFixedSubgroup θ) :=
        cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hreal hc
      let : CompactSpace K̃[C, θ] := preimage_compactSpace C (cartanFixedSubgroup θ) hp
      IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
        C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hθ hθi a φ rotK)
    (hCartan : IsCartanInvolution (mulAutDifferential θ hθ hθi))
    (ha : ∀ v : a, mulAutDifferential θ hθ hθi (v : Tangent G) = -(v : Tangent G))
    (χ : a.root → CharacterGroup R (P : Grp (Over (Spec R))))
    (hχ : letI : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
      ∀ α, IsAlgebraicAdjointWeight G.X.left (P : Grp (Over (Spec R))).X.left
        P.arrow.hom.hom.left (χ α) (φ α sl2E))
    (hχd : ∀ α v, characterTangentFunctional (P : Grp (Over (Spec R))) (χ α) v = α.1 (e v))
    (c : a.root → CocharacterGroup R (P : Grp (Over (Spec R))))
    (hcd : ∀ α, e (mfderiv 𝓘(ℝ, ℝ) (Chart (P : Grp (Over (Spec R)))) (cocharacterRealMap (c α))
      (1 : ℝˣ) (1 : ℝ)) = IsKilling.coroot α.1)
    (f : a.root → RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f α))
    (hdf : ∀ α (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f α) 1 v = φ α (sl2TangentLieEquiv v))
    {F : Type*} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [T2Space F] [ConnectedSpace F]
    (D : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) F)
    (hD : IsCoveringMap (D.proj : F → (S ⟶ G.X))) :
    let Q := IsKilling.rootSystem a
    let form := Q.posRootForm ℤ
    (∃ i : a.root, Q.IsG2 ∨ ∀ j, form.rootLength j ≤ form.rootLength i) ∧ (∀ i : a.root,
      let loop := rankOneRotationLoop (f i) (hf i).continuous
      hD.liftPath loop 1 (loop.source.trans D.proj.map_one.symm) 1 = 1 ↔
        ¬ (Q.IsG2 ∨ ∀ j, form.rootLength j ≤ form.rootLength i)) := by
  classical
  let K := cartanFixedSubgroup θ
  let : CompactSpace K :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hreal hc
  let : CompactSpace K̃[C, θ] := preimage_compactSpace C K hp
  let Q := IsKilling.rootSystem a
  let form := Q.posRootForm ℤ
  let nontrivial (i : a.root) := Q.IsG2 ∨ ∀ j, form.rootLength j ≤ form.rootLength i
  obtain ⟨n, cK₀, hK₀, hk, _⟩ := exists_lieGroup_cartanFixedSubgroup G ϑ hϑ θ hreal
  let := cK₀
  let := hK₀
  let cD := coverPreimageChartedSpace (V := Fin n → ℝ) D K hD
  let := cD
  let hLD := coverPreimage_lieGroup (V := Fin n → ℝ) D K hD
  let := hLD
  let : CompactSpace (D.preimage K) := preimage_compactSpace D K hD
  let ID := 𝓘(ℝ, Fin n → ℝ)
  have hi : ContMDiff ID (Chart G) ∞ (D.proj.comp (D.preimage K).subtype) :=
    hk.comp (coverPreimage_proj_isLocalDiffeomorph (V := Fin n → ℝ) D K hD).contMDiff
  obtain ⟨rD, hRD, _⟩ := hR.exists_for_second_cover hD hi f hf hdf
  obtain ⟨⟨i₀, hi₀⟩, hlong, hG₂⟩ :=
    prescribedRootElements_sq_criterion_of_algebraic_cartan G P hP hT
      ϑ hϑ hreal hc hA e he hD hRD hi hCartan ha χ hχ hχd c hcd f hf hdf
  have hsq (i : a.root) : (rD i Real.pi : F) ^ 2 = D.z ↔ nontrivial i := by
    by_cases h : Q.IsG2
    · exact iff_of_true (hG₂ h i) (Or.inl h)
    · have hn : Q.IsNotG2 := Q.not_isG2_iff_isNotG2.mp h
      simpa only [nontrivial, h, false_or] using hlong hn i
  refine ⟨⟨i₀, (hsq i₀).mp hi₀⟩, fun i ↦ ?_⟩
  let H := (hRD.2.2.2.2.2 i).2.1
  have hproj (t : ℝ) : D.proj (rD i t : F) = f i (sl2Rotation t) :=
    congrFun (H.project_eq_map_sl2Rotation hi (f i) (hf i) (hdf i)) t
  have hadd (s t : ℝ) : (rD i (s + t) : F) = (rD i s : F) * (rD i t : F) :=
    congrArg Subtype.val (H.2.2.1 s t)
  have hperiod : D.proj ((rD i Real.pi : F) ^ 2) = 1 := by
    rw [pow_two, ← hadd, ← two_mul, hproj, sl2Rotation_two_pi, map_one]
  have hendpoint := liftPath_rankOneRotationLoop_eq_sq D hD (f i) (hf i).continuous
    (fun t ↦ (rD i t : F)) (continuous_subtype_val.comp H.1.continuous)
    (congrArg Subtype.val H.2.1) hadd hproj
  change hD.liftPath _ 1 _ 1 = 1 ↔ ¬ nontrivial i
  rw [hendpoint, ← hsq]
  exact ⟨fun h hz ↦ D.z_ne_one (hz.symm.trans h),
    fun h ↦ ((D.kernel_iff _).mp hperiod).resolve_right h⟩


omit [IsTriangularizable ℝ a (Tangent G)] [FiniteDimensional ℝ EK]
  [BoundarylessManifold IK K̃[C, θ]] in
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- The monodromy of normalized full rotations determines the original
connected double cover and yields a unique lift of every continuous
group automorphism of the real group. -/
theorem existsUnique_cover_lift_of_algebraic_cartan
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    [IsAffine (P : Grp (Over (Spec R))).X.left] [Smooth (P : Grp (Over (Spec R))).X.hom]
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
    (e : Tangent (P : Grp (Over (Spec R))) ≃ₗ[ℝ] a)
    (he : let J : (S ⟶ (P : Grp (Over (Spec R))).X) →* (S ⟶ G.X) :=
        ((yonedaGrp.map P.arrow).app (op S)).hom
      ∀ v, (e v : Tangent G) = LieGroups.homLieDifferential
        (I := Chart (P : Grp (Over (Spec R)))) (J := Chart G) J v)
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hR : let : CompactSpace (cartanFixedSubgroup θ) :=
        cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hreal hc
      let : CompactSpace K̃[C, θ] := preimage_compactSpace C (cartanFixedSubgroup θ) hp
      IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
        C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hθ hθi a φ rotK)
    (hCartan : IsCartanInvolution (mulAutDifferential θ hθ hθi))
    (ha : ∀ v : a, mulAutDifferential θ hθ hθi (v : Tangent G) = -(v : Tangent G))
    (χ : a.root → CharacterGroup R (P : Grp (Over (Spec R))))
    (hχ : letI : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
      ∀ α, IsAlgebraicAdjointWeight G.X.left (P : Grp (Over (Spec R))).X.left
        P.arrow.hom.hom.left (χ α) (φ α sl2E))
    (hχd : ∀ α v, characterTangentFunctional (P : Grp (Over (Spec R))) (χ α) v = α.1 (e v))
    (c : a.root → CocharacterGroup R (P : Grp (Over (Spec R))))
    (hcd : ∀ α, e (mfderiv 𝓘(ℝ, ℝ) (Chart (P : Grp (Over (Spec R)))) (cocharacterRealMap (c α))
      (1 : ℝˣ) (1 : ℝ)) = IsKilling.coroot α.1)
    (f : a.root → RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f α))
    (hdf : ∀ α (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f α) 1 v = φ α (sl2TangentLieEquiv v))
    (f₀ : (S ⟶ G.X) ≃ₜ* (S ⟶ G.X)) :
    ∃! α : E ≃ₜ* E, ∀ x, C.proj (α x) = f₀ (C.proj x) := by
  classical
  let : ConnectedSpace (S ⟶ G.X) := C.surjective.connectedSpace hp.continuous
  let : LocallyPathConnectedSpace (S ⟶ G.X) :=
    ChartedSpace.locallyPathConnectedSpace (Fin (realPointsDimension G.X.left) → ℝ) (S ⟶ G.X)
  let : PathConnectedSpace (S ⟶ G.X) := PathConnectedSpace.of_locallyPathConnectedSpace
  let K := cartanFixedSubgroup θ
  let : CompactSpace K :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hreal hc
  let : CompactSpace K̃[C, θ] := preimage_compactSpace C K hp
  let := hR.2.2.2.2.1
  let Q := IsKilling.rootSystem a
  let form := Q.posRootForm ℤ
  let nontrivial (i : a.root) := Q.IsG2 ∨ ∀ j, form.rootLength j ≤ form.rootLength i
  apply DoubleCoverDifference.existsUnique_lift_of_common_monodromy C hp f₀
    (fun i ↦ rankOneRotationLoop (f i) (hf i).continuous) (fun i ↦ ¬ nontrivial i)
  intro F _ _ _ _ _ D hD
  obtain ⟨hex, hreturns⟩ := rankOneRotation_monodromy_of_algebraic_cartan G P hP hT
    ϑ hϑ hreal hc hA e he hp hR hCartan ha χ hχ hχd c hcd f hf hdf D hD
  exact ⟨hex.imp fun _ ↦ not_not_intro, hreturns⟩

variable {EE HE : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE] [TopologicalSpace HE]
  {IE : ModelWithCorners ℝ EE HE} [ChartedSpace HE E]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- The metaplectic roots of the original connected double cover of a split
simple group are the long roots outside type G₂. In type G₂ every root is
metaplectic. The characters, cocharacters, and normalized rank-one maps
are those of the given split Cartan.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem isMetaplecticRankOneMap_criterion_of_algebraic_cartan
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    [IsAffine (P : Grp (Over (Spec R))).X.left] [Smooth (P : Grp (Over (Spec R))).X.hom]
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
    (e : Tangent (P : Grp (Over (Spec R))) ≃ₗ[ℝ] a)
    (he : let J : (S ⟶ (P : Grp (Over (Spec R))).X) →* (S ⟶ G.X) :=
        ((yonedaGrp.map P.arrow).app (op S)).hom
      ∀ v, (e v : Tangent G) = LieGroups.homLieDifferential
        (I := Chart (P : Grp (Over (Spec R)))) (J := Chart G) J v)
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hR : let : CompactSpace (cartanFixedSubgroup θ) :=
        cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hreal hc
      let : CompactSpace K̃[C, θ] := preimage_compactSpace C (cartanFixedSubgroup θ) hp
      IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
        C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hθ hθi a φ rotK)
    (hi : ContMDiff IK (Chart G) ∞ (C.proj.comp (K̃[C, θ]).subtype))
    (hCartan : IsCartanInvolution (mulAutDifferential θ hθ hθi))
    (ha : ∀ v : a, mulAutDifferential θ hθ hθi (v : Tangent G) = -(v : Tangent G))
    (χ : a.root → CharacterGroup R (P : Grp (Over (Spec R))))
    (hχ : letI : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
      ∀ α, IsAlgebraicAdjointWeight G.X.left (P : Grp (Over (Spec R))).X.left
        P.arrow.hom.hom.left (χ α) (φ α sl2E))
    (hχd : ∀ α v, characterTangentFunctional (P : Grp (Over (Spec R))) (χ α) v = α.1 (e v))
    (c : a.root → CocharacterGroup R (P : Grp (Over (Spec R))))
    (hcd : ∀ α, e (mfderiv 𝓘(ℝ, ℝ) (Chart (P : Grp (Over (Spec R)))) (cocharacterRealMap (c α))
      (1 : ℝˣ) (1 : ℝ)) = IsKilling.coroot α.1)
    (f : a.root → RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f α))
    (hdf : ∀ α (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f α) 1 v = φ α (sl2TangentLieEquiv v))
    (F : a.root → (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E)
    (hd : ∀ α, C.proj.comp (F α) = (f α).comp sl2DoubleCover.proj)
    (hF : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IE ∞ (F α)) :
    let Q := IsKilling.rootSystem a
    let form := Q.posRootForm ℤ
    let metaplectic α := IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE)
      sl2DoubleCover (F α)
    (Q.IsNotG2 → ∀ α, metaplectic α ↔ ∀ β, form.rootLength β ≤ form.rootLength α) ∧
      (Q.IsG2 → ∀ α, metaplectic α) := by
  obtain ⟨_, hlong, hG2⟩ := prescribedRootElements_sq_criterion_of_algebraic_cartan G
    P hP hT ϑ hϑ hreal hc hA e he hp hR hi hCartan ha χ hχ hχd c hcd f hf hdf
  let : CompactSpace (cartanFixedSubgroup θ) :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hreal hc
  let : CompactSpace K̃[C, θ] := preimage_compactSpace C (cartanFixedSubgroup θ) hp
  have hmet := prescribedRootElements_sq_eq_kernel_iff_isMetaplectic hR hp hi f hf hdf F hd hF
  have hs (β : a.root) :
      prescribedRootElements hR β ^ 2 = (preimageCover C (compactCartanIntersection θ B)).z ↔
        (rotK β Real.pi : E) ^ 2 = C.z :=
    ⟨congrArg Subtype.val, fun h ↦ Subtype.ext h⟩
  exact ⟨fun h β ↦ (hmet β).symm.trans ((hs β).trans (hlong h β)),
    fun h β ↦ (hmet β).mp ((hs β).mpr (hG2 h β))⟩

end RootLengths

end Langlands.RealCoveringGroups
