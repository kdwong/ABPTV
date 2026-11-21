import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalMetaplecticRootCriterion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalClassAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedFamilyOnSplitCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanCentralizerGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticCenter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralCharacterClasses
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicTorusRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealLieSimplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitRealGroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.OriginalCompatibleTorus
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelCartanIntersection

/-! # The original compact Cartan and the base center -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

/-- Restricting a genuine Cartan central character along the literal global
center inclusion gives a genuine global central character.

Blueprint: unitary_shimura.original_pseudospherical_central_character_bijection
-/
theorem centralCharacter_globalRestriction_genuine
    {G E V : Type*} [Group G] [Group E]
    [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (M : Subgroup G)
    (j : Subgroup.center E →* Subgroup.center (C.preimage M))
    (hj : ∀ z, (((j z : C.preimage M) : E)) = (z : E))
    (ρ : Representation ℂ (C.preimage M) V)
    (χ : Subgroup.center (C.preimage M) →* ℂˣ)
    (hχ : HasCentralCharacter ρ χ) (hρ : (preimageCover C M).IsGenuine ρ) :
    (χ.comp j) ⟨C.z, z_mem_center C⟩ = -1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hz : (j ⟨C.z, z_mem_center C⟩ : C.preimage M) = (preimageCover C M).z :=
    Subtype.ext (hj ⟨C.z, z_mem_center C⟩)
  have h : (χ (j ⟨C.z, z_mem_center C⟩) : ℂ) • v = -v := by
    rw [← hχ, hz]
    exact hρ v
  apply Units.ext
  change (χ (j ⟨C.z, z_mem_center C⟩) : ℂ) = -1
  exact smul_left_injective ℂ hv (by simpa only [neg_one_smul] using h)

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, Model Y)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]

local instance originalGlobalCharactersAlgebraicGroup : IsAlgebraicGroup G.X.left (Spec R) := {
  toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
  toLocallyOfFiniteType := inferInstance }

local notation "Tangent" => GroupLieAlgebra (Chart G) (S ⟶ G.X)

local instance originalGlobalCharactersFinite : FiniteDimensional ℝ Tangent :=
  inferInstanceAs (FiniteDimensional ℝ (Model G))

variable (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
  (θ : MulAut (S ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
  (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
    {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [T2Space E] [ConnectedSpace E]
  (C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) E)
  (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))

/-- A regular element of the original splitting Cartan identifies the
actual global base center as a subgroup of the original split torus.
This proves containment in the original split torus.

Blueprint: unitary_shimura.original_pseudospherical_central_character_bijection
-/
theorem center_le_splitTorus_points_of_regularCartan
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R)))) :
    let T := (P : Grp (Over (Spec R)))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    let j : (S ⟶ T.X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
    ∀ (a : LieSubalgebra ℝ Tangent) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a Tangent],
      (LieGroups.homLieDifferential (I := Chart T) (J := Chart G) j).toLinearMap.range = a.toSubmodule →
      ∀ H : a, (∀ α : a.root, α.1 H ≠ 0) →
        Subgroup.center (S ⟶ G.X) ≤ subgroupSchemePoints G P S := by
  intro T _ _ _ j a _ _ hrange H hreg
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  have he := algebraicRealPointCentralizer_exp_eq_splitTorus_of_regular_roots
    P hP hT a hrange H hreg
  rw [← he, subgroupSchemePoints_algebraicRealPointCentralizer]
  exact Subgroup.center_le_centralizer _

include ϑ hϑ hθ in
set_option backward.isDefEq.respectTransparency false in
/-- Once the actual finite global base center lies in the original split
torus, it lies in the original compact Cartan. Finiteness is explicit in
this auxiliary lemma, not an assumption of the original principal result.

Blueprint: unitary_shimura.original_pseudospherical_central_character_bijection
-/
theorem center_le_compactCartanIntersection_of_finite_center
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
    (B : Subgroup (S ⟶ G.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
    [CompactSpace (cartanFixedSubgroup θ)] [Finite (Subgroup.center (S ⟶ G.X))]
    (hZ : Subgroup.center (S ⟶ G.X) ≤ subgroupSchemePoints G P S) :
    Subgroup.center (S ⟶ G.X) ≤ compactCartanIntersection θ B := by
  let T := (P : Grp (Over (Spec R)))
  let j : (S ⟶ T.X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
  have hji : Function.Injective j := subgroupSchemePoints_injective G P S
  let Z := Subgroup.center (S ⟶ G.X)
  let H := Z.comap j
  let : Finite H := Finite.of_injective (j.subgroupComap Z) (fun x y h ↦
    Subtype.ext (hji (congrArg Subtype.val h)))
  let : CompactSpace H := Finite.compactSpace
  obtain ⟨_, hsq⟩ := Langlands.Tori.compactSubgroup_finite_and_sq_eq_one T hT H
  have hM := (cartanInvolution_inverts_splitCartan G P hP hT ϑ hϑ θ hθ B hA).2
  intro z hz
  apply (hM z).mpr
  refine ⟨hA.symm ▸ hZ hz, ?_⟩
  obtain ⟨p, hp⟩ := hZ hz
  let t : S ⟶ T.X := p
  have ht : j t = z := hp
  let q : H := ⟨t, by change j t ∈ Z; rw [ht]; exact hz⟩
  have he := congrArg (fun x : H ↦ j (x : S ⟶ T.X)) (hsq q)
  change j (t ^ 2) = j 1 at he
  rwa [map_pow, map_one, ht] at he

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- A central time-one exponential from an actual split torus is the identity
when the original adjoint Lie action is faithful. The split-torus centralizer
comparison makes its entire exponential line central, so its tangent lies in
the zero Lie center.

Blueprint: unitary_shimura.original_pseudospherical_central_character_bijection
-/
theorem splitTorus_exp_eq_one_of_mem_center
    (T : Grp (Over (Spec R))) [IsAffine T.X.left] [Smooth T.X.hom]
    (j : T ⟶ G) (hT : IsSplitTorus ℝ T)
    [LieModule.IsFaithful ℝ Tangent Tangent] :
    let J : (S ⟶ T.X) →* (S ⟶ G.X) := ((yonedaGrp.map j).app (op S)).hom
    ∀ (Y : GroupLieAlgebra (Chart T) (S ⟶ T.X)),
      J (lieGroupExp (I := Chart T) Y) ∈ Subgroup.center (S ⟶ G.X) →
        J (lieGroupExp (I := Chart T) Y) = 1 := by
  intro J Y hz
  let : j.hom.hom.left.IsOver (Spec R) := ⟨j.hom.hom.w⟩
  let : IsMonHom (j.hom.hom.left.asOver (Spec R)) := by
    change IsMonHom j.hom.hom
    infer_instance
  have hJs : ContMDiff (Chart T) (Chart G) ∞ J :=
    contMDiff_realPointsMap T.X.left j.hom.hom.left
  let H : Tangent := LieGroups.homLieDifferential (I := Chart T) (J := Chart G) J Y
  have hn : J (lieGroupExp (I := Chart T) Y) = lieGroupExp (I := Chart G) H :=
    lieGroupExp_naturality J hJs Y
  have hz' : lieGroupExp (I := Chart G) H ∈ Subgroup.center (S ⟶ G.X) := hn ▸ hz
  have hcent := centralizer_exp_line_eq_singleton_of_splitTorus j hT H
    (show H ∈ (LieGroups.homLieDifferential (I := Chart T) (J := Chart G) J).toLinearMap.range
      from ⟨Y, rfl⟩)
  have hline (g : S ⟶ G.X) : g ∈ Subgroup.centralizer
      (Set.range fun t : ℝ ↦ lieGroupExp (I := Chart G) (t • H)) := by
    rw [hcent, Subgroup.mem_centralizer_iff]
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact (Subgroup.mem_center_iff.mp hz' g).symm
  let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
  let : T2Space (points ℝ G.X.left ℝ) := realPoints_t2Space G.X.left
  let : ChartedSpace (Model G) (points ℝ G.X.left ℝ) := realPointsChartedSpace G.X.left
  let : LieGroup (Chart G) ∞ (points ℝ G.X.left ℝ) := realPoints_lieGroup G.X.left
  obtain ⟨n, ρ, hρi, hρc⟩ := exists_faithful_continuous_matrixRepresentation G.X.left
  let M := Matrix (Fin n) (Fin n) ℝ
  let : NormedAddCommGroup M := inferInstanceAs (NormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ))
  let : NormedSpace ℝ M := inferInstanceAs (NormedSpace ℝ (Matrix (Fin n) (Fin n) ℝ))
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  have hρ : ContMDiff (Chart G) 𝓘(ℝ, M) ∞ ρ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ hρc
  have hLie (X : Tangent) : ⁅X, H⁆ = 0 := by
    apply lie_eq_zero_of_adjoint_exp_smul_fixed ρ hρ hρi X H
    intro t
    exact (mem_centralizer_exp_line_iff (I := Chart G) H
      (lieGroupExp (I := Chart G) (t • X))).mp (hline _)
  have hH : H ∈ LieAlgebra.center ℝ Tangent :=
    (LieModule.mem_maxTrivSubmodule ℝ Tangent Tangent H).mpr hLie
  rw [LieAlgebra.center_eq_bot] at hH
  have hzero : H = 0 := hH
  exact hn.trans (by rw [hzero, lieGroupExp_zero])

include ϑ hϑ hθ in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- The actual base center lies in the compact Cartan once it lies in the
original split torus and the original Lie center vanishes. No finiteness of
the group center is assumed.

Blueprint: unitary_shimura.original_pseudospherical_central_character_bijection
-/
theorem center_le_compactCartanIntersection_of_faithful_lie
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
    (B : Subgroup (S ⟶ G.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
    [CompactSpace (cartanFixedSubgroup θ)]
    [LieModule.IsFaithful ℝ Tangent Tangent]
    (hZ : Subgroup.center (S ⟶ G.X) ≤ subgroupSchemePoints G P S) :
    Subgroup.center (S ⟶ G.X) ≤ compactCartanIntersection θ B := by
  let T := (P : Grp (Over (Spec R)))
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth T.X.hom := hT.smooth
  let j : (S ⟶ T.X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
  have hM := (cartanInvolution_inverts_splitCartan G P hP hT ϑ hϑ θ hθ B hA).2
  intro z hz
  apply (hM z).mpr
  refine ⟨hA.symm ▸ hZ hz, ?_⟩
  obtain ⟨p, hp⟩ := hZ hz
  let t : S ⟶ T.X := p
  have ht : j t = z := hp
  let : Smooth (T.X.left ↘ Spec R) := ‹Smooth T.X.hom›
  obtain ⟨Y, hY⟩ := square_eq_torus_lieGroupExp hT t
  have hcentral : j (lieGroupExp (I := Chart T) Y) ∈ Subgroup.center (S ⟶ G.X) := by
    rw [← hY, map_pow, ht]
    exact (Subgroup.center _).pow_mem hz 2
  have he := splitTorus_exp_eq_one_of_mem_center G T P.arrow hT Y hcentral
  calc
    z ^ 2 = j (t ^ 2) := by rw [map_pow, ht]
    _ = j (lieGroupExp (I := Chart T) Y) := congrArg j hY
    _ = 1 := he

include ϑ hϑ hθ hc in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
/-- The original base center lies in its original compact Cartan. The
compatible torus is the one furnished by the geometric construction
used for Proposition 5.2.

Blueprint: unitary_shimura.original_compact_cartan_contains_center
-/
theorem center_le_original_compactCartanIntersection
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀) :
    Subgroup.center (S ⟶ G.X) ≤
      compactCartanIntersection θ (subgroupSchemePoints G B₀ S) := by
  classical
  have hGobj : Grp.mk (G.X.left.asOver (Spec R)) = G := rfl
  have hsimple' := hG.isGeometricallyAlmostSimple
  have hsplit' := hG.hasSplitMaximalTorus
  have hsimple : IsGeometricallyAlmostSimple ℝ ℂ G := hGobj ▸ hsimple'
  have hsplit : HasSplitMaximalTorus ℝ ℂ G := hGobj ▸ hsplit'
  let := isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm G hsimple ϑ hϑ θ hθ hc
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  obtain ⟨T, hT, hSplit, hTB, hstable⟩ :=
    exists_original_compatible_splitMaximalTorus G hsimple hsplit B₀ hB ϑ hϑ θ hθ hc
  have hA := borelThetaIntersection_geometricBorel_eq_stable_splitTorus
    G T B₀ hT hSplit hB hTB ϑ hϑ θ hθ hc hstable
  let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
  let : IsAffine (T : Grp (Over (Spec R))).X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : Smooth (T : Grp (Over (Spec R))).X.hom := hSplit.smooth
  obtain ⟨nK, cK, hLK, hcomp, hs, hi, hK, a, hCartan, htri, eT,
      heT, ha, hab, φ, rot, f, χ, coroot, hφ, hrot, hf, hdf, _⟩ :=
    exists_original_splitLinear_root_data G T θ hT hSplit ϑ hϑ hθ hc
      (subgroupSchemePoints G B₀ S) hA
  let := cK
  let := hLK
  let := hcomp
  let := hCartan
  let := htri
  let j : (S ⟶ (T : Grp (Over (Spec R))).X) →* (S ⟶ G.X) :=
    ((yonedaGrp.map T.arrow).app (op S)).hom
  have hrange : (LieGroups.homLieDifferential (I := Chart (T : Grp (Over (Spec R))))
      (J := Chart G) j).toLinearMap.range = a.toSubmodule := by
    ext X
    constructor
    · rintro ⟨Y, rfl⟩
      exact (heT Y) ▸ (eT Y).property
    · intro hX
      obtain ⟨Y, hY⟩ := eT.surjective ⟨X, hX⟩
      exact ⟨Y, (heT Y).symm.trans (congrArg Subtype.val hY)⟩
  have hnonzero (α : a.root) : ∃ X : a, (α.1 : a →ₗ[ℝ] ℝ) X ≠ 0 := by
    by_contra! hz
    exact a.isNonZero_coe_root α (funext hz)
  obtain ⟨H, hreg⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun α : a.root ↦ (α.1 : a →ₗ[ℝ] ℝ)) hnonzero
  have hZ := center_le_splitTorus_points_of_regularCartan G T hT.1 hSplit a hrange H hreg
  exact center_le_compactCartanIntersection_of_faithful_lie G ϑ hϑ θ hθ T hT.1 hSplit
    (subgroupSchemePoints G B₀ S) hA hZ

end Langlands.RealCoveringGroups
