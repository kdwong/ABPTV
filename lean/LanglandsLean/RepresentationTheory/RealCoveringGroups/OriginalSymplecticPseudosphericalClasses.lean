import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedFamilyOnSplitCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalClassAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanRealSpectrum
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticSignConjugacy
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalMetaplecticRootCriterion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticRootFamilyEndpoints
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Exceptional pseudospherical central characters in the original symplectic family

The home node is `unitary_shimura.symplectic_pseudospherical_central_characters`,
in `RepresentationTheory.RealCoveringGroups`. The original smooth affine real
algebraic group, geometric Borel, algebraic Cartan involution, compact real
form and connected nontrivial double cover are retained. The family condition
is a topological group isomorphism with the actual standard matrix group
`Sp(4n, ℝ)`, with `n ≥ 1`; it is not a supplied Cartan or endpoint comparison.

The prescribed geometric split torus supplies the normalized root family.
Its involutive endpoints are compared with the lifted short-coroot signs.
The genuine pseudospherical representations use the original spectral
condition and the isomorphism-class quotient.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

section Transport

variable {«ι» G E : Type*} [Fintype «ι»] [DecidableEq «ι»]
  [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [T2Space E]

/-- Pulling the actual sign Cartan back through a topological family isomorphism
retains abelianity of its covering preimage. This makes no identification with
the original Borel's finite Cartan. -/
theorem commute_preimage_comap_symplecticCorootSigns
    (e : G ≃ₜ* Matrix.symplecticGroup «ι» ℝ)
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hp : IsCoveringMap (C.proj : E → G))
    (x y : C.preimage ((symplecticCorootSigns («ι» := «ι»)).range.comap
      e.toMulEquiv.toMonoidHom)) : Commute x y := by
  let CSp : RealCoveringGroup.AlgebraicDoubleCover (Matrix.symplecticGroup «ι» ℝ) E := {
    proj := e.toMulEquiv.toMonoidHom.comp C.proj
    z := C.z
    z_ne_one := C.z_ne_one
    z_mul_z := C.z_mul_z
    z_central := C.z_central
    surjective := e.surjective.comp C.surjective
    kernel_iff := by
      intro t
      change e (C.proj t) = 1 ↔ t = 1 ∨ t = C.z
      constructor
      · intro h
        exact (C.kernel_iff t).mp (e.injective (h.trans (map_one e).symm))
      · intro h
        rw [(C.kernel_iff t).mpr h, map_one] }
  have hpSp : IsCoveringMap (CSp.proj : E → Matrix.symplecticGroup «ι» ℝ) :=
    hp.homeomorph_comp e.toHomeomorph
  let u : CSp.preimage (symplecticCorootSigns («ι» := «ι»)).range := ⟨(x : E), x.property⟩
  let v : CSp.preimage (symplecticCorootSigns («ι» := «ι»)).range := ⟨(y : E), y.property⟩
  have h := commute_preimage_symplecticCorootSigns CSp hpSp u v
  exact Subtype.ext (congrArg Subtype.val h.eq)

/-- The center of the covering preimage of the pulled-back standard sign Cartan
projects onto that whole subgroup. The comparison with the original Borel
Cartan is a separate geometric assertion. -/
theorem map_center_preimage_comap_symplecticCorootSigns
    (e : G ≃ₜ* Matrix.symplecticGroup «ι» ℝ)
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hp : IsCoveringMap (C.proj : E → G)) :
    let M := (symplecticCorootSigns («ι» := «ι»)).range.comap e.toMulEquiv.toMonoidHom
    (Subgroup.center (C.preimage M)).map (C.proj.comp (C.preimage M).subtype) = M := by
  dsimp only
  apply le_antisymm
  · rintro g ⟨x, _, rfl⟩
    exact x.property
  · intro g hg
    obtain ⟨x, hx⟩ := C.surjective g
    let u : C.preimage ((symplecticCorootSigns («ι» := «ι»)).range.comap
        e.toMulEquiv.toMonoidHom) := ⟨x, by
      change C.proj x ∈ (symplecticCorootSigns («ι» := «ι»)).range.comap
        e.toMulEquiv.toMonoidHom
      rwa [hx]⟩
    refine ⟨u, ?_, hx⟩
    exact Subgroup.mem_center_iff.mpr fun v ↦
      (commute_preimage_comap_symplecticCorootSigns e C hp v u).eq

/-- The base global center lies in the pulled-back standard sign Cartan.
This uses the actual symplectic center computation and the same family map. -/
theorem center_le_comap_symplecticCorootSigns
    (i₀ : «ι») (e : G ≃ₜ* Matrix.symplecticGroup «ι» ℝ) :
    Subgroup.center G ≤ (symplecticCorootSigns («ι» := «ι»)).range.comap
      e.toMulEquiv.toMonoidHom := by
  intro x hx
  have hcentral : e x ∈ Subgroup.center (Matrix.symplecticGroup «ι» ℝ) := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    simpa only [map_mul] using congrArg e ((Subgroup.mem_center_iff.mp hx) z)
  change e x ∈ (symplecticCorootSigns («ι» := «ι»)).range
  rcases (mem_center_realSymplecticGroup_iff i₀ (e x)).mp hcentral with h | h
  · have he : e x = 1 := Subtype.ext h
    rw [he]
    exact (symplecticCorootSigns («ι» := «ι»)).range.one_mem
  · refine ⟨Multiplicative.ofAdd (fun _ : «ι» ↦ (1 : ℤ)), ?_⟩
    exact Subtype.ext (symplecticCorootSigns_allOnes.trans h.symm)

end Transport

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

local instance originalSymplecticAlgebraicGroup : IsAlgebraicGroup G.X.left (Spec R) := {
  toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
  toLocallyOfFiniteType := inferInstance }

local notation "Tangent" => GroupLieAlgebra (Chart G) (S ⟶ G.X)

local instance originalSymplecticFinite : FiniteDimensional ℝ Tangent :=
  inferInstanceAs (FiniteDimensional ℝ (Model G))

variable (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
  (θ : MulAut (S ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
  (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
    {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [T2Space E] [ConnectedSpace E]
  (C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) E)
  (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))

include ϑ hϑ hθ hc in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
open scoped Matrix.Norms.Operator in
attribute [local instance] LieRing.ofAssociativeRing in
/-- One symplectic family isomorphism identifies the prescribed split
Cartan with the full diagonal subgroup and the prescribed finite Cartan
with its sign subgroup. -/
theorem exists_original_symplectic_splitCartan_coordinates
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (r : ℕ) (eSp : (S ⟶ G.X) ≃ₜ* Matrix.symplecticGroup (Fin r) ℝ) :
    ∃ e : (S ⟶ G.X) ≃ₜ* Matrix.symplecticGroup (Fin r) ℝ,
      (∀ x, x ∈ borelThetaIntersection θ (subgroupSchemePoints G B₀ S) ↔
        (e x : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ).IsDiag) ∧
      compactCartanIntersection θ (subgroupSchemePoints G B₀ S) =
        (symplecticCorootSigns («ι» := Fin r)).range.comap
          e.toMulEquiv.toMonoidHom := by
  classical
  have hGobj : Grp.mk (G.X.left.asOver (Spec R)) = G := rfl
  have hsimple : IsGeometricallyAlmostSimple ℝ ℂ G := hGobj ▸ hG.isGeometricallyAlmostSimple
  let := isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm G hsimple ϑ hϑ θ hθ hc
  have hsplit : HasSplitMaximalTorus ℝ ℂ G := hGobj ▸ hG.hasSplitMaximalTorus
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  obtain ⟨T, hT, hSplit, hTB, hstable⟩ :=
    exists_original_compatible_splitMaximalTorus G hsimple hsplit B₀ hB ϑ hϑ θ hθ hc
  have hA := borelThetaIntersection_geometricBorel_eq_stable_splitTorus
    G T B₀ hT hSplit hB hTB ϑ hϑ θ hθ hc hstable
  let B := subgroupSchemePoints G B₀ S
  let M := compactCartanIntersection θ B
  let A := (T : Grp (Over (Spec R)))
  let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
  let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : Smooth A.X.hom := hSplit.smooth
  let i := T.arrow.hom.hom.left
  let : i.IsOver (Spec R) := ⟨Over.w T.arrow.hom.hom⟩
  let : IsMonHom (i.asOver (Spec R)) := inferInstanceAs (IsMonHom T.arrow.hom.hom)
  let J : (S ⟶ A.X) →* (S ⟶ G.X) := realPointsMap i
  let hJ : ContMDiff (Chart A) (Chart G) ∞ J := contMDiff_realPointsMap A.X.left i
  let a := (LieGroups.homLieHom J hJ).range
  have ha := splitMaximalTorus_realDifferential_isSplitCartan G T hT hSplit ϑ hϑ θ hθ hc
  let : a.IsCartanSubalgebra := ha.1
  let : IsTriangularizable ℝ a Tangent := ha.2
  have hf (α : a.root) : ∃ x : a, (α.1 : a →ₗ[ℝ] ℝ) x ≠ 0 := by
    by_contra! hz
    exact a.isNonZero_coe_root α (funext hz)
  obtain ⟨H, hH⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun α : a.root ↦ (α.1 : a →ₗ[ℝ] ℝ)) hf
  let z := lieGroupExp (I := Chart G) (H : Tangent)
  have hcentralizer : algebraicRealPointCentralizer G z = T :=
    algebraicRealPointCentralizer_exp_eq_splitTorus_of_regular_roots T hT.1 hSplit a rfl H hH
  let : CompactSpace (cartanFixedSubgroup θ) :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
  have hZ (x : S ⟶ G.X) : x ∈ borelThetaIntersection θ B ↔ Commute x z := by
    change x ∈ borelThetaIntersection θ (subgroupSchemePoints G B₀ S) ↔ _
    rw [hA, ← hcentralizer, subgroupSchemePoints_algebraicRealPointCentralizer,
      Subgroup.mem_centralizer_singleton_iff] <;> rfl
  have hab (x y : S ⟶ G.X) (hx : Commute x z) (hy : Commute y z) : Commute x y := by
    let j : (S ⟶ A.X) →* (S ⟶ G.X) := ((yonedaGrp.map T.arrow).app (op S)).hom
    have hmem (t : S ⟶ G.X) (ht : Commute t z) : t ∈ j.range := by
      change t ∈ subgroupSchemePoints G T S
      rw [← hA]
      exact (hZ t).mpr ht
    obtain ⟨p, hp⟩ := hmem x hx
    obtain ⟨q, hq⟩ := hmem y hy
    rw [← hp, ← hq]
    exact (show Commute p q from Langlands.Tori.realPoints_mul_comm A hSplit p q).map j
  have hM (x : S ⟶ G.X) : x ∈ M ↔ Commute x z ∧ x ^ 2 = 1 := by
    rw [← hZ x]
    exact (cartanInvolution_inverts_splitCartan G T hT.1 hSplit ϑ hϑ θ hθ B hA).2 x
  let indices := Fin r ⊕ Fin r
  let V := indices → ℝ
  let Mat := Matrix indices indices ℝ
  let : CompleteSpace Mat := FiniteDimensional.complete ℝ Mat
  let q : (S ⟶ G.X) →* Mat :=
    (Matrix.symplecticGroup (Fin r) ℝ).subtype.comp eSp.toMulEquiv.toMonoidHom
  let ρ : (S ⟶ G.X) →* Matˣ := q.toHomUnits
  have hq : Continuous q := continuous_subtype_val.comp eSp.continuous
  have hρc : Continuous ρ :=
    Units.continuous_iff.mpr ⟨hq, hq.comp (contMDiff_inv (Chart G) ∞).continuous⟩
  let hρ : ContMDiff (Chart G) 𝓘(ℝ, Mat) ∞ ρ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ hρc
  let d : Tangent →ₗ⁅ℝ⁆ Mat := LieGroups.unitsLieAlgebraEquiv.toLieHom.comp
    (LieGroups.homLieHom (I := Chart G) (J := 𝓘(ℝ, Mat)) ρ hρ)
  let dV : Tangent →ₗ⁅ℝ⁆ Module.End ℝ V :=
    (Matrix.toLinAlgEquiv' : Mat ≃ₐ[ℝ] Module.End ℝ V).toLieEquiv.toLieHom.comp d
  let : LieRingModule Tangent V := LieRingModule.compLieHom V dV
  let : LieModule ℝ Tangent V := LieModule.compLieHom V dV
  have hD : (⨆ t : ℝ, Module.End.eigenspace (Matrix.toLin' (d (H : Tangent))) t) = ⊤ :=
    iSup_eigenspace_toEnd_eq_top_of_splitCartan a H
  have he : (eSp z : Mat) = NormedSpace.exp (d (H : Tangent)) := by
    change (ρ (lieGroupExp (I := Chart G) (H : Tangent)) : Mat) = _
    rw [lieGroupExp_naturality ρ hρ, units_val_lieGroupExp]
    rfl
  have hspan : (⨆ t : ℝ, Module.End.eigenspace (Matrix.toLin' (eSp z : Mat)) t) = ⊤ := by
    rw [he]
    exact iSup_eigenspace_toLin'_exp_eq_top _ hD
  obtain ⟨e, hdiag⟩ := exists_equiv_symplectic_diagonal_of_abelian_centralizer eSp z hab hspan
  refine ⟨e, fun x ↦ (hZ x).trans (hdiag x), ?_⟩
  ext x
  change x ∈ M ↔ e x ∈ (symplecticCorootSigns («ι» := Fin r)).range
  rw [hM x, hdiag x, mem_range_symplecticCorootSigns_iff_isDiag_and_sq_eq_one]
  refine and_congr_right fun _ ↦ ⟨fun hx ↦ ?_, fun hx ↦ e.injective ?_⟩
  · rw [← map_pow, hx, map_one]
  · rw [map_pow, hx, map_one]

include ϑ hϑ hθ hc in
set_option backward.isDefEq.respectTransparency false in
/-- The actual original finite Cartan admits standard symplectic sign
coordinates after a suitable family isomorphism. The comparison uses the
centralizer of a regular exponential of the original split Cartan. -/
theorem exists_original_symplectic_finiteCartan_coordinates
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (r : ℕ) (eSp : (S ⟶ G.X) ≃ₜ* Matrix.symplecticGroup (Fin r) ℝ) :
    ∃ e : (S ⟶ G.X) ≃ₜ* Matrix.symplecticGroup (Fin r) ℝ,
      compactCartanIntersection θ (subgroupSchemePoints G B₀ S) =
        (symplecticCorootSigns («ι» := Fin r)).range.comap e.toMulEquiv.toMonoidHom := by
  obtain ⟨e, _, hM⟩ := exists_original_symplectic_splitCartan_coordinates
    (G := G) (ϑ := ϑ) (hϑ := hϑ) (θ := θ) (hθ := hθ) (hc := hc) hG B₀ hB r eSp
  exact ⟨e, hM⟩

include ϑ hϑ hθ hc hp in
omit [ConnectedSpace E] in
set_option backward.isDefEq.respectTransparency false in
/-- The center of the actual original symplectic covering Cartan projects
onto the whole original finite Cartan, using its square-one description and
the abelianity of the covering preimage of a symplectic square-one subgroup. -/
theorem map_center_original_symplectic_coveringCartan
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (r : ℕ) (eSp : (S ⟶ G.X) ≃ₜ* Matrix.symplecticGroup (Fin r) ℝ) :
    let M := compactCartanIntersection θ (subgroupSchemePoints G B₀ S)
    (Subgroup.center (C.preimage M)).map (C.proj.comp (C.preimage M).subtype) = M := by
  have hGobj : Grp.mk (G.X.left.asOver (Spec R)) = G := rfl
  have hsimple : IsGeometricallyAlmostSimple ℝ ℂ G := hGobj ▸ hG.isGeometricallyAlmostSimple
  have hsplit : HasSplitMaximalTorus ℝ ℂ G := hGobj ▸ hG.hasSplitMaximalTorus
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  obtain ⟨T, hT, hSplit, hTB, hstable⟩ :=
    exists_original_compatible_splitMaximalTorus G hsimple hsplit B₀ hB ϑ hϑ θ hθ hc
  have hA := borelThetaIntersection_geometricBorel_eq_stable_splitTorus
    G T B₀ hT hSplit hB hTB ϑ hϑ θ hθ hc hstable
  let : CompactSpace (cartanFixedSubgroup θ) :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
  exact map_center_preimage_eq_of_symplectic_sq_eq_one eSp C hp
    (compactCartanIntersection θ (subgroupSchemePoints G B₀ S))
    (compactCartanIntersection_finite_and_sq_eq_one
      G T hT.1 hSplit θ (subgroupSchemePoints G B₀ S) hA).2

include ϑ hϑ hθ hc in
set_option backward.isDefEq.respectTransparency false in
/-- The actual global center of the original symplectic cover lies in its
original covering Cartan. The inclusion follows from the actual base-center
calculation and the named original finite-Cartan coordinate comparison. -/
theorem center_le_original_symplectic_coveringCartan
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (r : ℕ) (hr : 1 ≤ r)
    (eSp : (S ⟶ G.X) ≃ₜ* Matrix.symplecticGroup (Fin r) ℝ) :
    Subgroup.center E ≤ C.preimage
      (compactCartanIntersection θ (subgroupSchemePoints G B₀ S)) := by
  obtain ⟨e, hM⟩ := exists_original_symplectic_finiteCartan_coordinates
    (G := G) (ϑ := ϑ) (hϑ := hϑ) (θ := θ) (hθ := hθ) (hc := hc) hG B₀ hB r eSp
  let i₀ : Fin r := ⟨0, hr⟩
  rw [center_eq_preimage_center_of_preconnected C]
  intro x hx
  change C.proj x ∈ compactCartanIntersection θ (subgroupSchemePoints G B₀ S)
  rw [hM]
  exact center_le_comap_symplecticCorootSigns i₀ e hx

include ϑ hϑ hθ hc hp in
set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
open scoped Matrix.Norms.Operator in
/-- In the original symplectic exceptional family there are exactly two
isomorphism classes of irreducible genuine pseudospherical Cartan types,
and their actual global central characters agree.

This is the symplectic branch of ABPTV Lemma 5.1(2). The original Borel
and Cartan determine the normalized rotations and their lifted endpoints.

Blueprint: unitary_shimura.symplectic_pseudospherical_central_characters, unitary_shimura.pseudospherical_central_character_exceptions
-/
theorem exists_original_symplectic_pseudospherical_classes
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (n : ℕ) (hn : 1 ≤ n)
    (eSp : (S ⟶ G.X) ≃ₜ* Matrix.symplecticGroup (Fin (2 * n)) ℝ) :
    let B := subgroupSchemePoints G B₀ S
    let A := borelThetaIntersection θ B
    let Kt := C.preimage (cartanFixedSubgroup θ)
    let D := C.preimage (compactCartanIntersection θ B)
    ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A) (cK : ChartedSpace (Fin nK → ℝ) Kt),
      let := cA
      let := cK
      let IA := 𝓘(ℝ, Fin nA → ℝ)
      let IK := 𝓘(ℝ, Fin nK → ℝ)
      ∃ (hLA : LieGroup IA ∞ A) (hLK : LieGroup IK ∞ Kt) (hcomp : CompactSpace Kt),
        let := hLA
        let := hLK
        let := hcomp
        ∃ (a : LieSubalgebra ℝ Tangent) (ha : a.IsCartanSubalgebra)
          (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
          (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
          let := ha
          ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent)
            (rot : a.root → ℝ → Kt)
            (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
              C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hs hsi a φ rot),
            let P : ObjectProperty (FDRep ℂ D) :=
              fun π ↦ (preimageCover C (compactCartanIntersection θ B)).IsGenuine π.ρ ∧
                IsPseudosphericalMType hR π.ρ
            let X := Quotient (isIsomorphicSetoid (ObjectProperty.FullSubcategory P))
            Nat.card X = 2 ∧
              ∃ (j : Subgroup.center E →* Subgroup.center D)
                (χ : X → (Subgroup.center D →* ℂˣ)),
                (∀ z, (((j z : D) : E)) = (z : E)) ∧
                (∀ π : ObjectProperty.FullSubcategory P,
                  HasCentralCharacter π.obj.ρ (χ (Quotient.mk _ π))) ∧
                ∀ x y : X, (χ x).comp j = (χ y).comp j := by
  classical
  let B := subgroupSchemePoints G B₀ S
  let A := borelThetaIntersection θ B
  let M := compactCartanIntersection θ B
  let D := C.preimage M
  let : ChartedSpace (Model G) E := localHomeomorphPullbackChartedSpace hp.isLocalHomeomorph
  let : LieGroup (Chart G) ∞ E := localHomeomorphPullback_lieGroup C.proj hp.isLocalHomeomorph
  have hC : IsLieGroupDoubleCover (IG := Chart G) (IE := Chart G) C :=
    ⟨hp, (localHomeomorphPullback_isLocalDiffeomorph hp.isLocalHomeomorph).contMDiff⟩
  have hGobj : Grp.mk (G.X.left.asOver (Spec R)) = G := rfl
  have hsimple : IsGeometricallyAlmostSimple ℝ ℂ G := hGobj ▸ hG.isGeometricallyAlmostSimple
  have hsplit : HasSplitMaximalTorus ℝ ℂ G := hGobj ▸ hG.hasSplitMaximalTorus
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  obtain ⟨T, hT, hSplit, hTB, hstable⟩ :=
    exists_original_compatible_splitMaximalTorus G hsimple hsplit B₀ hB ϑ hϑ θ hθ hc
  have hA := borelThetaIntersection_geometricBorel_eq_stable_splitTorus
    G T B₀ hT hSplit hB hTB ϑ hϑ θ hθ hc hstable
  let TT := (T : Grp (Over (Spec R)))
  let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
  let : IsAffine TT.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : Smooth TT.X.hom := hSplit.smooth
  let : CompactSpace (cartanFixedSubgroup θ) :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
  let : Finite M := (compactCartanIntersection_finite_and_sq_eq_one G T hT.1 hSplit θ B hA).1
  let : Finite D := finite_preimage_of_finite C M
  let J : (S ⟶ TT.X) →* (S ⟶ G.X) := ((yonedaGrp.map T.arrow).app (op S)).hom
  have hcomm (x y : A) : Commute (x : S ⟶ G.X) (y : S ⟶ G.X) := by
    have hrange : A = J.range := hA
    obtain ⟨u, hu⟩ := (show (x : S ⟶ G.X) ∈ J.range from hrange ▸ x.property)
    obtain ⟨v, hv⟩ := (show (y : S ⟶ G.X) ∈ J.range from hrange ▸ y.property)
    rw [← hu, ← hv]
    exact (show Commute u v from realPoints_mul_comm TT hSplit u v).map J
  obtain ⟨nA, nK, cA, cK, hLA, hLK, hcomp, a, ha, hs, hsi, hrad, φ, rot, χ, c, f, F, hR,
    _, _, _, _, hf, hdf, hF, hproj, hi, hneg, hlength, hG2, _⟩ :=
      exists_original_metaplectic_root_criterion G T hT hSplit ϑ hϑ θ hθ B hA hc C hC hsimple
  let := cA
  let := cK
  let := hLA
  let := hLK
  let := hcomp
  let := ha
  let := hrad
  let := hR.2.2.2.2.1
  let := isSimple_realLie_of_geometricallyAlmostSimple G hsimple
  let I₀ := Fin (2 * n)
  let SMat := Matrix (I₀ ⊕ I₀) (I₀ ⊕ I₀) ℝ
  obtain ⟨e, heA, heM⟩ := exists_original_symplectic_splitCartan_coordinates
    G ϑ hϑ θ hθ hc hG B₀ hB (2 * n) eSp
  let IA := 𝓘(ℝ, Fin nA → ℝ)
  obtain ⟨d, hde, hd⟩ := exists_symplecticLieEquiv_with_diagonal_cartan
    (Chart G) e A IA a hR.2.2.2.1 (fun x hx ↦ (heA x).mp hx)
  let i₀ : I₀ := ⟨0, by omega⟩
  let i₁ : I₀ := ⟨1, by omega⟩
  let : Nonempty I₀ := ⟨i₀⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  have hEven : Even (Fintype.card I₀) := by
    simpa only [I₀, Fintype.card_fin] using even_two_mul n
  obtain ⟨α₀, _⟩ := exists_symplectic_root_of_difference a d hd i₀ i₁ hi₀₁
  let Q := IsKilling.rootSystem a
  let metaplectic (α : a.root) := IsMetaplecticRankOneMap
    (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := Chart G) sl2DoubleCover (F α)
  have hmet : ∃ α : a.root, metaplectic α := by
    by_cases h : Q.IsG2
    · exact ⟨α₀, hG2 h α₀⟩
    · obtain ⟨α, _, hα⟩ := Finset.exists_max_image Finset.univ
        (fun β : a.root ↦ (Q.posRootForm ℤ).rootLength β) ⟨α₀, Finset.mem_univ _⟩
      exact ⟨α, (hlength ((RootPairing.not_isG2_iff_isNotG2 Q).mp h) α).mpr
        (fun β ↦ hα β (Finset.mem_univ _))⟩
  have hsq (α : a.root) : (rot α Real.pi : E) ^ 2 = 1 ↔ ¬ metaplectic α := by
    constructor
    · intro h hm
      have hz := (prescribedRootElements_sq_eq_kernel_iff_isMetaplectic
        hR hp hi f hf hdf F hproj hF α).mpr hm
      exact C.z_ne_one ((congrArg (fun x : D ↦ (x : E)) hz).symm.trans h)
    · intro h
      exact congrArg (fun x : D ↦ (x : E))
        (prescribedRootElements_sq_eq_one_and_mem_center_of_not_metaplectic
          hR hp hi f hf hdf F hproj hF hneg hcomm α h).1
  have hne : ∃ α, (rot α Real.pi : E) ^ 2 ≠ 1 := by
    obtain ⟨α, hm⟩ := hmet
    exact ⟨α, fun h ↦ (hsq α).mp h hm⟩
  let CSp := symplecticCoverOfEquiv C e.toMulEquiv
  have hpSp : IsCoveringMap (CSp.proj : E → Matrix.symplecticGroup I₀ ℝ) :=
    hp.homeomorph_comp e.toHomeomorph
  obtain ⟨L, hL, hLp, hzL, hLpShort⟩ :=
    exists_symplecticCoordinateRotationsLift_with_shortCoroot_subgroup CSp hpSp
  have hπ (α : a.root) : (e (C.proj (rot α Real.pi : E)) : SMat).IsDiag :=
    (heA _).mp (show C.proj (rot α Real.pi : E) ∈ M from (hR.2.2.2.2.2 α).2.2).1
  have hH := symplectic_prescribed_involutive_endpoint_subgroup C (cartanFixedSubgroup θ)
    hp e d hde L hL hLp a hd θ hs hsi hneg φ (fun α ↦ (hR.2.2.2.2.2 α).1)
    rot (fun α ↦ (hR.2.2.2.2.2 α).2.1) hπ hne
  let N := {α : a.root // ¬ metaplectic α}
  let m (α : N) : Subgroup.center D :=
    ⟨prescribedRootElements hR α.val,
      (prescribedRootElements_sq_eq_one_and_mem_center_of_not_metaplectic
        hR hp hi f hf hdf F hproj hF hneg hcomm α.val α.property).2⟩
  let k : Subgroup.center D →* E := D.subtype.comp (Subgroup.center D).subtype
  let H := Subgroup.closure (Set.range m)
  let HSp := Subgroup.closure (Set.range fun ij : I₀ × I₀ ↦
    (L.comp symplecticHalfTurnAngles) (Multiplicative.ofAdd (Pi.single ij.1 1 - Pi.single ij.2 1)))
  have hRange : Set.range (k ∘ m) =
      Set.range (fun α : {α : a.root // (rot α Real.pi : E) ^ 2 = 1} ↦
        (rot α.val Real.pi : E)) := by
    ext x
    constructor
    · rintro ⟨⟨α, hα⟩, rfl⟩
      exact ⟨⟨α, (hsq α).mpr hα⟩, rfl⟩
    · rintro ⟨⟨α, hα⟩, rfl⟩
      exact ⟨⟨α, (hsq α).mp hα⟩, rfl⟩
  have hMap : H.map k = HSp := by
    change (Subgroup.closure (Set.range m)).map k = HSp
    rw [MonoidHom.map_closure, ← Set.range_comp, hRange]
    exact hH
  have hzH : (⟨(preimageCover C M).z, z_mem_center (preimageCover C M)⟩ :
      Subgroup.center D) ∉ H := by
    intro hz
    apply hzL
    change CSp.z ∈ HSp
    rw [← hMap]
    exact Subgroup.mem_map_of_mem k hz
  let U : Set (Multiplicative (I₀ → ℤ)) := {x | ∃ i j, i ≠ j ∧
    (x.toAdd = Pi.single i 1 - Pi.single j 1 ∨ x.toAdd = Pi.single i 1 + Pi.single j 1)}
  let W := (symplecticCorootSigns («ι» := I₀)).range
  have hMW : M = W.comap e.toMonoidHom := heM
  have hmemW (x : S ⟶ G.X) : x ∈ M ↔ e x ∈ W := by
    change x ∈ M ↔ x ∈ W.comap e.toMonoidHom
    rw [hMW]
  let H₁ := Subgroup.closure (symplecticCorootSigns '' U)
  have hModel : Subgroup.closure (Set.range (fun α : N ↦ e (C.proj (k (m α))))) = H₁ := by
    change Subgroup.closure (Set.range (CSp.proj ∘ k ∘ m)) = H₁
    rw [Set.range_comp, Set.range_comp, ← MonoidHom.map_closure, ← MonoidHom.map_closure]
    change (H.map k).map CSp.proj = H₁
    rw [hMap]
    exact hLpShort
  let Z₀ := Subgroup.map (preimageCover C M).proj (Subgroup.center D)
  let pZ := (preimageCover C M).proj.subgroupMap (Subgroup.center D)
  let H₀ := Subgroup.closure (Set.range (fun α : N ↦ pZ (m α)))
  let jZ : Z₀ →* W :=
    ((e.toMulEquiv.toMonoidHom.comp M.subtype).comp Z₀.subtype).codRestrict W
      (fun z ↦ (hmemW _).mp (z : M).property)
  have hjZi : Function.Injective jZ := by
    intro x y h
    exact Subtype.ext (Subtype.ext (e.injective (congrArg Subtype.val h)))
  have hjZs : Function.Surjective jZ := by
    intro w
    have hCenter : (Subgroup.center D).map (C.proj.comp D.subtype) = M :=
      map_center_original_symplectic_coveringCartan G ϑ hϑ θ hθ hc C hp
        hG B₀ hB (2 * n) eSp
    let x := e.symm (w : Matrix.symplecticGroup I₀ ℝ)
    have hx : x ∈ M := by
      apply (hmemW x).mpr
      change e (e.symm (w : Matrix.symplecticGroup I₀ ℝ)) ∈ W
      rw [e.apply_symm_apply]
      exact w.property
    obtain ⟨z, hz, hz'⟩ := (show x ∈ (Subgroup.center D).map (C.proj.comp D.subtype) from
      hCenter.symm ▸ hx)
    refine ⟨⟨(preimageCover C M).proj z, ⟨z, hz, rfl⟩⟩, Subtype.ext ?_⟩
    change e (C.proj (z : E)) = (w : Matrix.symplecticGroup I₀ ℝ)
    rw [show C.proj (z : E) = x from hz', e.apply_symm_apply]
  let qW := (symplecticCorootSigns («ι» := I₀)).rangeRestrict
  have hW : H₀.map jZ = Subgroup.closure (qW '' U) := by
    apply Subgroup.map_injective (f := W.subtype) Subtype.coe_injective
    calc
      (H₀.map jZ).map W.subtype = H₁ := by
        rw [Subgroup.map_map]
        change (Subgroup.closure (Set.range (fun α : N ↦ pZ (m α)))).map
          (W.subtype.comp jZ) = H₁
        rw [MonoidHom.map_closure, ← Set.range_comp]
        exact hModel
      _ = (Subgroup.closure (qW '' U)).map W.subtype := by
        rw [MonoidHom.map_closure, Set.image_image]
        rfl
  have hIndex : H₀.index = 2 := by
    rw [← Subgroup.index_map_eq H₀ hjZs ((jZ.ker_eq_bot_iff.mpr hjZi).le.trans bot_le), hW]
    exact index_symplectic_shortRoot_corootSigns i₀ i₁ hi₀₁ hEven
  have hGlobal : Subgroup.center (S ⟶ G.X) ≤
      Subgroup.closure (Set.range (fun α : N ↦ C.proj (k (m α)))) := by
    intro x hx
    have he : e x ∈ Subgroup.center (Matrix.symplecticGroup I₀ ℝ) := by
      rw [Subgroup.mem_center_iff] at hx ⊢
      intro y
      obtain ⟨z, rfl⟩ := e.surjective y
      simpa only [map_mul] using congrArg e (hx z)
    have hm : e x ∈ H₁ := center_le_closure_symplectic_shortRoot_corootSigns i₀ i₁ hi₀₁ hEven he
    rw [← hModel] at hm
    change e x ∈ Subgroup.closure
      (Set.range (e.toMulEquiv.toMonoidHom ∘ fun α : N ↦ C.proj (k (m α)))) at hm
    rw [Set.range_comp, ← MonoidHom.map_closure] at hm
    obtain ⟨y, hy, hyx⟩ := hm
    exact e.injective hyx ▸ hy
  have hCount := (natCard_pseudosphericalClasses
    hR hp hi f hf hdf F hproj hF hneg hcomm hzH).trans hIndex
  obtain ⟨j, hj, hCommon⟩ := pseudosphericalCentralCharacters_common_globalRestriction
    hR hp hi f hf hdf F hproj hF hneg hcomm hGlobal
  let eχ := pseudosphericalCentralCharacterEquiv hR hp hi f hf hdf F hproj hF hneg hcomm
  refine ⟨nA, nK, cA, cK, hLA, hLK, hcomp, a, ha, hs, hsi, φ, rot, hR,
    hCount, j, (fun x ↦ (eχ x).1), hj, ?_, hCommon⟩
  exact (pseudosphericalClassAction_spec hR hp hi f hf hdf F hproj hF hneg hcomm).1

end Langlands.RealCoveringGroups


