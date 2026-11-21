import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactCartanCenter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactCartanFromInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalMetaplecticRootCriterion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealLieSimplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalWeylInvariance
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitRealGroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelCartanIntersection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.OriginalCompatibleTorus
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringPositiveCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringCartanCenterFactors

/-!
# The centres of the original covering Cartans in simply laced type and type G₂

The compact centre is the global centre. The full Cartan centre is its product
with the image of the identity component under the continuous splitting.

The home entry is `unitary_shimura.original_split_cartan_centers`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule Topology
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (S ⟶ Grp.X G)

local instance splitCartanCentersTopologicalGroup (T : Grp (Over (Spec R)))
    [IsAffine T.X.left] : IsTopologicalGroup (S ⟶ T.X) :=
  realPoints_isTopologicalGroup (G := T.X.left)

local instance splitCartanCentersAlgebraicGroup (G : Grp (Over (Spec R)))
    [IsAffine G.X.left] [Smooth G.X.hom] : IsAlgebraicGroup G.X.left (Spec R) where
  toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
  toLocallyOfFiniteType := inferInstance

local instance splitCartanCentersFiniteDimensional (G : Grp (Over (Spec R)))
    [IsAffine G.X.left] [Smooth G.X.hom] : FiniteDimensional ℝ (Tangent G) :=
  inferInstanceAs (FiniteDimensional ℝ (Model G))

private theorem range_le_center_preimage_of_continuous_lift
    {G E P : Type*} [Group G] [Group E] [Group P] [TopologicalSpace G]
    [TopologicalSpace E] [IsTopologicalGroup E] [TopologicalSpace P] [PreconnectedSpace P]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hp : IsCoveringMap (C.proj : E → G)) (A : Subgroup G)
    (hcomm : ∀ u v : A, Commute (u : G) (v : G))
    (s : P →* E) (hs : Continuous s) (hA : ∀ p, C.proj (s p) ∈ A) :
    s.range ≤ (Subgroup.center (C.preimage A)).map (C.preimage A).subtype := by
  rintro _ ⟨p, rfl⟩
  refine ⟨⟨s p, hA p⟩, Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext ?_, rfl⟩
  have h := hp.eq_of_comp_eq
    (g₁ := fun q : P ↦ (y : E) * s q) (g₂ := fun q : P ↦ s q * (y : E))
    (continuous_const.mul hs) (hs.mul continuous_const)
    (by
      funext q
      simp only [Function.comp_apply, map_mul]
      exact (hcomm ⟨C.proj y, y.property⟩ ⟨C.proj (s q), hA q⟩).eq)
    1 (by simp)
  exact congrFun h p

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6500000 in
private theorem splitCartan_centers_of_compatible_torus
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected (G.X.left ↘ Spec R)]
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (P : Subobject G) (hP : IsGeometricMaximalTorus ℝ ℂ G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
    (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (B : Subgroup (S ⟶ G.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [T2Space E] [ConnectedSpace E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) E)
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hRoot : ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a (Tangent G)] [LieAlgebra.IsSimple ℝ (Tangent G)],
      let Q := IsKilling.rootSystem a
      Q.IsG2 ∨ ∀ α β, (Q.posRootForm ℤ).rootLength β ≤ (Q.posRootForm ℤ).rootLength α) :
    let M := compactCartanIntersection θ B
    let A := borelThetaIntersection θ B
    let A₀ := Subgroup.connectedComponentOfOne A
    (Subgroup.center (C.preimage M)).map (C.preimage M).subtype = Subgroup.center E ∧
      ∃ s : A₀ →* E, Continuous s ∧ (∀ x : A₀, C.proj (s x) = ((x : A) : S ⟶ G.X)) ∧
        (Subgroup.center (C.preimage A)).map (C.preimage A).subtype =
          Subgroup.center E ⊔ s.range := by
  classical
  intro M A A₀
  let T := (P : Grp (Over (Spec R)))
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth T.X.hom := hT.smooth
  let : Smooth (T.X.left ↘ Spec R) := hT.smooth
  let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
  let : IsMonHom (P.arrow.hom.hom.left.asOver (Spec R)) :=
    inferInstanceAs (IsMonHom P.arrow.hom.hom)
  let j : (S ⟶ T.X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
  let : ChartedSpace (Model G) E := localHomeomorphPullbackChartedSpace hp.isLocalHomeomorph
  let : LieGroup (Chart G) ∞ E := localHomeomorphPullback_lieGroup C.proj hp.isLocalHomeomorph
  have hlocal := localHomeomorphPullback_isLocalDiffeomorph (V := Model G) hp.isLocalHomeomorph
  have hC : IsLieGroupDoubleCover (IG := Chart G) (IE := Chart G) C := ⟨hp, hlocal.contMDiff⟩
  have hGobj : Grp.mk (G.X.left.asOver (Spec R)) = G := rfl
  have hsimple : IsGeometricallyAlmostSimple ℝ ℂ G := hGobj ▸ hG.isGeometricallyAlmostSimple
  have hrange : A = j.range := hA
  have hcomm (x y : A) : Commute (x : S ⟶ G.X) (y : S ⟶ G.X) := by
    obtain ⟨u, hu⟩ := (show (x : S ⟶ G.X) ∈ j.range from hrange ▸ x.property)
    obtain ⟨v, hv⟩ := (show (y : S ⟶ G.X) ∈ j.range from hrange ▸ y.property)
    rw [← hu, ← hv]
    exact (show Commute u v from realPoints_mul_comm T hT u v).map j
  let : CompactSpace (cartanFixedSubgroup θ) :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
  obtain ⟨nA, nK, cA, cK, hLA, hLK, hcomp, a, ha, hs, hsi, hrad, φ, rot, χ, c, f, F, hR,
      hχ, hχall, hcoroot, hd, hf, hdf, hF, hproj, hi, hneg, hlength, hG2, eA, heA, _⟩ :=
    exists_original_metaplectic_root_criterion G P hP hT ϑ hϑ θ hθ B hA hc C hC hsimple
  let := cA
  let := cK
  let := hLA
  let := hLK
  let := hcomp
  let := ha
  let := hrad
  let := hR.2.2.2.2.1
  let := isSimple_realLie_of_geometricallyAlmostSimple G hsimple
  let Q := IsKilling.rootSystem a
  have hall : ∀ α, IsMetaplecticRankOneMap
      (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := Chart G) sl2DoubleCover (F α) := by
    rcases hRoot a with ht | hlen
    · exact hG2 ht
    · by_cases ht : Q.IsG2
      · exact hG2 ht
      · intro α
        exact (hlength ((RootPairing.not_isG2_iff_isNotG2 Q).mp ht) α).mpr (hlen α)
  have hsq (α : a.root) : (prescribedRootElements hR α : E) ^ 2 ≠ 1 := by
    have he := (prescribedRootElements_sq_eq_kernel_iff_isMetaplectic
      hR hp hi f hf hdf F hproj hF α).mpr (hall α)
    change ((prescribedRootElements hR α ^ 2 : C.preimage M) : E) ≠ 1
    rw [he]
    exact C.z_ne_one
  let dj := LieGroups.homLieDifferential (I := Chart T) (J := Chart G) j
  have hcartanRange : dj.toLinearMap.range = a.toSubmodule := by
    ext X
    constructor
    · rintro ⟨Y, rfl⟩
      exact (heA Y) ▸ (eA Y).property
    · intro hX
      obtain ⟨Y, hY⟩ := eA.surjective ⟨X, hX⟩
      exact ⟨Y, (heA Y).symm.trans (congrArg Subtype.val hY)⟩
  have hnonzero (α : a.root) : ∃ X : a, (α.1 : a →ₗ[ℝ] ℝ) X ≠ 0 := by
    by_contra! hz
    exact a.isNonZero_coe_root α (funext hz)
  obtain ⟨H, hreg⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun α : a.root ↦ (α.1 : a →ₗ[ℝ] ℝ)) hnonzero
  have hZ := center_le_splitTorus_points_of_regularCartan G P hP.1 hT a hcartanRange H hreg
  have hBase := center_le_compactCartanIntersection_of_faithful_lie G ϑ hϑ θ hθ P hP.1 hT B hA hZ
  have hEM : Subgroup.center E ≤ C.preimage M := by
    rw [center_eq_preimage_center_of_preconnected C]
    exact fun _ hx ↦ hBase hx
  have hM : (Subgroup.center (C.preimage M)).map (C.preimage M).subtype = Subgroup.center E := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact coveringCartan_center_le_global_center_of_endpoint_squares
        hR hp hi hneg hcomm hsq ⟨x, hx⟩
    · intro x hx
      refine ⟨⟨x, hEM hx⟩, Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext ?_, rfl⟩
      exact Subgroup.mem_center_iff.mp hx (y : E)
  refine ⟨hM, ?_⟩
  have hj : Function.Injective j := subgroupSchemePoints_injective G P S
  have hjs : ContMDiff (Chart T) (Chart G) ∞ j :=
    contMDiff_realPointsMap T.X.left P.arrow.hom.hom.left
  obtain ⟨_, liftExp, _, hliftCont, _, hliftProj, _, _⟩ :=
    exists_lifted_splitTorus_exponential T hT (Chart G) (Chart G) C.proj hp hlocal j hj hjs
  let : CommGroup (S ⟶ T.X) :=
    { (inferInstance : Group (S ⟶ T.X)) with mul_comm := realPoints_mul_comm T hT }
  let N := (powMonoidHom (α := S ⟶ T.X) 2).ker
  have hN (x : S ⟶ T.X) : x ∈ N ↔ x ^ 2 = 1 := Iff.rfl
  have hMN : M = N.map j :=
    originalCompactCartan_eq_map_squareOne_of_involution G P hP.1 hT ϑ hϑ θ hθ B hA N hN
  obtain ⟨m, logA, _, hlog, hfactor, hm₀, _⟩ :=
    exists_smooth_splitTorus_cartan_logarithm T hT N hN
  let jA := j.codRestrict A (fun t ↦ hrange.symm ▸ ⟨t, rfl⟩)
  let eA' : (S ⟶ T.X) ≃* A := MulEquiv.ofBijective jA
    ⟨fun _ _ h ↦ hj (congrArg Subtype.val h), fun x ↦ by
      obtain ⟨t, ht⟩ := (show (x : S ⟶ G.X) ∈ j.range from hrange ▸ x.property)
      exact ⟨t, Subtype.ext ht⟩⟩
  have hjEmb : IsEmbedding (j : (S ⟶ T.X) → (S ⟶ G.X)) := by
    let : TopologicalSpace (points ℝ T.X.left ℝ) := realPointsTopology T.X.left
    let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
    exact (isClosedEmbedding_realPoints_closedImmersion
      (G := G.X.left) (H := T.X.left) P.arrow.hom.hom).isEmbedding
  have heA' : Continuous eA' := hjs.continuous.subtype_mk _
  have hinv : Continuous eA'.symm := hjEmb.isInducing.continuous_iff.mpr (by
    have heq : j ∘ eA'.symm = (A.subtype : A → (S ⟶ G.X)) := by
      funext x
      exact congrArg Subtype.val (eA'.apply_symm_apply x)
    rw [heq]
    exact continuous_subtype_val)
  let e := LieGroups.lieAlgebraModelEquiv (I := Chart T) (G := S ⟶ T.X)
  let coordinates := e.toLinearEquiv.toAddEquiv.toAddMonoidHom.toMultiplicative
  let s : A₀ →* E :=
    liftExp.comp (coordinates.comp (logA.comp (eA'.symm.toMonoidHom.comp A₀.subtype)))
  have hsc : Continuous s :=
    hliftCont.continuous.comp (hlog.continuous.comp (hinv.comp continuous_subtype_val))
  have hsp (x : A₀) : C.proj (s x) = ((x : A) : S ⟶ G.X) := by
    let t := eA'.symm (x : A)
    have ht : t ∈ Subgroup.connectedComponentOfOne (S ⟶ T.X) := by
      have h := hinv.mapsTo_connectedComponent 1 x.property
      rwa [map_one] at h
    change C.proj (liftExp (Multiplicative.ofAdd (e (logA t).toAdd))) = ((x : A) : S ⟶ G.X)
    rw [hliftProj, e.symm_apply_apply]
    have hx := hfactor t
    rw [hm₀ t ht, Subgroup.coe_one, one_mul] at hx
    rw [hx]
    exact congrArg Subtype.val (eA'.apply_symm_apply (x : A))
  refine ⟨s, hsc, hsp, ?_⟩
  have hsA (x : A₀) : C.proj (s x) ∈ A := hsp x ▸ (x : A).property
  let : PreconnectedSpace A₀ := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_connectedComponent (x := (1 : A)))
  apply map_center_preimage_eq_sup_of_cartan_factors C M A inf_le_left s hM
    (range_le_center_preimage_of_continuous_lift C hp A hcomm s hsc hsA)
  intro x hx
  obtain ⟨t, rfl⟩ := (show x ∈ j.range from hrange ▸ hx)
  let p := lieGroupExp (I := Chart T) (logA t).toAdd
  have hp₀ : p ∈ Subgroup.connectedComponentOfOne (S ⟶ T.X) := by
    change p ∈ (Subgroup.connectedComponentOfOne (S ⟶ T.X) : Set (S ⟶ T.X))
    rw [← range_splitTorus_lieGroupExp T hT]
    exact ⟨(logA t).toAdd, rfl⟩
  have hpA : eA' p ∈ A₀ := by
    have h := heA'.mapsTo_connectedComponent 1 hp₀
    rwa [map_one] at h
  refine ⟨j (m t), ?_, ⟨eA' p, hpA⟩, ?_⟩
  · rw [hMN]
    exact ⟨m t, (m t).property, rfl⟩
  · rw [hsp]
    change j (m t) * j p = j t
    exact (map_mul j _ _).symm.trans (congrArg j (hfactor t))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
/-- Lemma 3.12 of ABPTV. For the prescribed Borel and the connected double
cover, equal root lengths or type G₂ give both centre equalities. The positive
factor in the full equality is embedded by the continuous splitting.

Blueprint: unitary_shimura.original_split_cartan_centers
-/
theorem original_splitCartan_centers_of_simplyLaced_or_G2
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected (G.X.left ↘ Spec R)]
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
    (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [T2Space E] [ConnectedSpace E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) E)
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hRoot : ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a (Tangent G)] [LieAlgebra.IsSimple ℝ (Tangent G)],
      let Q := IsKilling.rootSystem a
      Q.IsG2 ∨ ∀ α β, (Q.posRootForm ℤ).rootLength β ≤ (Q.posRootForm ℤ).rootLength α) :
    let B := subgroupSchemePoints G B₀ S
    let M := compactCartanIntersection θ B
    let A := borelThetaIntersection θ B
    let A₀ := Subgroup.connectedComponentOfOne A
    (Subgroup.center (C.preimage M)).map (C.preimage M).subtype = Subgroup.center E ∧
      ∃ s : A₀ →* E, Continuous s ∧ (∀ x : A₀, C.proj (s x) = ((x : A) : S ⟶ G.X)) ∧
        (Subgroup.center (C.preimage A)).map (C.preimage A).subtype =
          Subgroup.center E ⊔ s.range := by
  have hGobj : Grp.mk (G.X.left.asOver (Spec R)) = G := rfl
  have hsimple : IsGeometricallyAlmostSimple ℝ ℂ G := hGobj ▸ hG.isGeometricallyAlmostSimple
  have hsplit : HasSplitMaximalTorus ℝ ℂ G := hGobj ▸ hG.hasSplitMaximalTorus
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  obtain ⟨P, hP, hT, hPB, hstable⟩ :=
    exists_original_compatible_splitMaximalTorus G hsimple hsplit B₀ hB ϑ hϑ θ hθ hc
  have hA := borelThetaIntersection_geometricBorel_eq_stable_splitTorus
    G P B₀ hP hT hB hPB ϑ hϑ θ hθ hc hstable
  exact splitCartan_centers_of_compatible_torus G hG P hP hT ϑ hϑ θ hθ hc
    (subgroupSchemePoints G B₀ S) hA C hp hRoot

end Langlands.RealCoveringGroups
