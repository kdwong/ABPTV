import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanComponents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoverConnectedness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexNormalizerWeylGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedQuarterReflection
import Mathlib.Topology.Algebra.Group.Quotient

/-! # Components of the original split real group -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "SR" => specOver ℝ ℝ

local instance originalCompactComponentsOver (X : Grp (Over (Spec RR))) :
    X.X.left.Over (Spec RR) := ⟨X.X.hom⟩
local instance originalCompactComponentsGrpObj (X : Grp (Over (Spec RR))) :
    GrpObj (X.X.left.asOver (Spec RR)) := X.grp
local instance originalCompactComponentsSmooth (X : Grp (Over (Spec RR))) [h : Smooth X.X.hom] :
    Smooth (X.X.left ↘ Spec RR) := h
local instance originalCompactComponentsTopology (X : Grp (Over (Spec RR))) :
    TopologicalSpace (SR ⟶ X.X) := realPointsTopology X.X.left
local instance originalCompactComponentsCharted (X : Grp (Over (Spec RR))) [IsAffine X.X.left] [Smooth X.X.hom] :
    ChartedSpace (Fin (realPointsDimension X.X.left) → ℝ) (SR ⟶ X.X) :=
  realPointsChartedSpace X.X.left
local notation "Chart" X:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X X))) → ℝ)
local notation "Tangent" X:arg => GroupLieAlgebra (Chart X) (SR ⟶ Grp.X X)
local instance originalCompactComponentsLieGroup (X : Grp (Over (Spec RR))) [IsAffine X.X.left] [Smooth X.X.hom] :
    LieGroup (Chart X) ∞ (SR ⟶ X.X) := realPoints_lieGroup X.X.left
local instance originalCompactComponentsRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance originalCompactComponentsT2 (X : Grp (Over (Spec RR))) [IsAffine X.X.left] :
    T2Space (SR ⟶ X.X) := realPoints_t2Space X.X.left
local instance originalCompactComponentsFinite (X : Grp (Over (Spec RR))) [IsAffine X.X.left] [Smooth X.X.hom] :
    FiniteDimensional ℝ (Tangent X) := by
  change FiniteDimensional ℝ (Fin (realPointsDimension X.X.left) → ℝ)
  infer_instance
local instance originalCompactComponentsAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

variable (G : Grp (Over (Spec RR))) (P : Subobject G)
  [IsAffine G.X.left] [Smooth G.X.hom]
  [IsAffine (Subobject.underlying.obj P).X.left] [Smooth (Subobject.underlying.obj P).X.hom]

local notation "T" => (P : Grp (Over (Spec RR)))
local notation "j" => P.arrow.hom.hom
local notation "TR" => subgroupSchemePoints G P SR

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1900000 in
private theorem mem_realNormalizer_of_adjoint_preserves
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ T)
    (a : LieSubalgebra ℝ (Tangent G)) (eA : Tangent T ≃ₗ[ℝ] a)
    (heA : let J : (SR ⟶ (T).X) →* (SR ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op SR)).hom
      ∀ v, (eA v : Tangent G) =
        LieGroups.homLieDifferential (I := Chart T) (J := Chart G) J v)
    (g : SR ⟶ G.X)
    (h : ∀ X ∈ a, LieGroups.lieAdjointEquiv (I := Chart G) g X ∈ a)
    (hi : ∀ X ∈ a, (LieGroups.lieAdjointEquiv (I := Chart G) g).symm X ∈ a) :
    g ∈ Subgroup.normalizer (TR : Set (SR ⟶ G.X)) := by
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : Smooth ((T).X.left ↘ Spec RR) := inferInstanceAs (Smooth (T).X.hom)
  let : Smooth (G.X.left ↘ Spec RR) := inferInstanceAs (Smooth G.X.hom)
  let J : (SR ⟶ (T).X) →* (SR ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op SR)).hom
  have hpres (p : SR ⟶ G.X)
      (hp : ∀ X ∈ a, LieGroups.lieAdjointEquiv (I := Chart G) p X ∈ a)
      (x : SR ⟶ G.X) (hx : x ∈ TR) : MulAut.conj p x ∈ TR := by
    obtain ⟨s, hs⟩ := exists_torus_conjugation_of_tangent_range hT P.arrow p (by
      dsimp only
      intro v
      let A := LieGroups.lieAdjointEquiv (I := Chart G) p
      let z : a := ⟨A (eA v : Tangent G), hp _ (eA v).property⟩
      refine ⟨eA.symm z, ?_⟩
      change LieGroups.lieAdjoint (I := Chart G) p
        (LieGroups.homLieDifferential (I := Chart T) (J := Chart G) J v) =
        LieGroups.homLieDifferential (I := Chart T) (J := Chart G) J (eA.symm z)
      rw [← heA v, ← heA (eA.symm z), eA.apply_symm_apply]
      rfl)
    obtain ⟨t, rfl⟩ := (mem_subgroupSchemePoints_iff G P SR _).mp hx
    apply (mem_subgroupSchemePoints_iff G P SR _).mpr
    refine ⟨t ≫ s.hom.hom, ?_⟩
    rw [Category.assoc, hs, ← Category.assoc, realPoint_comp_conjugationByRealPoint]
    rfl
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  refine ⟨hpres g h x, fun hx ↦ ?_⟩
  have hi' (X : Tangent G) (hX : X ∈ a) : LieGroups.lieAdjointEquiv (I := Chart G) g⁻¹ X ∈ a := by
    rw [LieGroups.lieAdjointEquiv_inv]
    exact hi X hX
  have hx' := hpres g⁻¹ hi' (MulAut.conj g x) hx
  simpa only [MulAut.conj_apply, inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel,
    mul_one] using hx'

variable [GeometricallyConnected G.X.hom] [HasCentralRadical ℝ (Tangent G)]
  (θ : MulAut (SR ⟶ G.X))

local notation "KC" => cartanFixedSubgroup θ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4800000 in
/-- For the original split Cartan and compact subgroup, every real
connected component contains a point of their intersection. The
compact Cartan therefore surjects onto the finite component quotient.
The kernel of the map from the compact subgroup is its identity component.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_compactCartan_mem_connectedComponent
    {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK (cartanFixedSubgroup θ)]
    [LieGroup IK ∞ (cartanFixedSubgroup θ)] [hKC : CompactSpace (cartanFixedSubgroup θ)]
    (hP : IsGeometricMaximalTorus ℝ ℂ G P) (hT : IsSplitTorus ℝ T)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (Chart G) (Chart G) ∞ θ) (hi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (Tangent G)]
    (eA : Tangent T ≃ₗ[ℝ] a)
    (heA : let J : (SR ⟶ (T).X) →* (SR ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op SR)).hom
      ∀ v, (eA v : Tangent G) =
        LieGroups.homLieDifferential (I := Chart T) (J := Chart G) J v)
    (ha : ∀ x : a, mulAutDifferential θ hs hi (x : Tangent G) = -(x : Tangent G))
    (hab : ∀ x y : a, ⁅(x : Tangent G), (y : Tangent G)⁆ = 0)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent G)
    (rot : a.root → ℝ → KC)
    (hφ : ∀ i : a.root, IsNormalizedRootHom (C := ↥KC) (IG := Chart G) (IC := IK)
      a (KC).subtype θ hs hi i (φ i))
    (hγ : ∀ i : a.root, IsNormalizedRootRotation (K := ↥KC) (IG := Chart G) (IK := IK)
      (KC).subtype (φ i) (rot i))
    (f : a.root → RealCoveringGroup.RealSL 2 →* (SR ⟶ G.X))
    (hf : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f i))
    (hdf : ∀ i (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f i) 1 v = φ i (sl2TangentLieEquiv v))
    (χ : a.root → CharacterGroup RR T)
    (hχ : let : (j).left.IsOver (Spec RR) := ⟨Over.w j⟩
      ∀ i, χ i ≠ (0 : T ⟶ 𝔾ₘ RR) ∧ IsAlgebraicAdjointWeight G.X.left
        (T).X.left (j).left (χ i) (φ i sl2E))
    (hχall : let : (j).left.IsOver (Spec RR) := ⟨Over.w j⟩
      ∀ ξ : CharacterGroup RR T, ξ ≠ (0 : T ⟶ 𝔾ₘ RR) →
        (∃ X : Tangent G, X ≠ 0 ∧ IsAlgebraicAdjointWeight G.X.left (T).X.left (j).left ξ X) →
          ∃ i, χ i = ξ)
    (hdχ : ∀ i v, characterTangentFunctional T (χ i) v = i.1 (eA v)) :
    let : IsTopologicalGroup (SR ⟶ G.X) := topologicalGroup_of_lieGroup (Chart G) ∞
    let G₀ := Subgroup.connectedComponentOfOne (SR ⟶ G.X)
    let : G₀.Normal := connectedComponentOfOne_normal _
    let q := QuotientGroup.mk' G₀
    (∀ x : SR ⟶ G.X, ∃ m : ↥(KC ⊓ TR), (m : SR ⟶ G.X) ∈ connectedComponent x) ∧
      Function.Surjective (q.comp (KC ⊓ TR).subtype) ∧ Function.Surjective (q.comp (KC).subtype) ∧
      Finite ((SR ⟶ G.X) ⧸ G₀) ∧ (∀ x y : (SR ⟶ G.X) ⧸ G₀, Commute x y) ∧
      (q.comp (KC).subtype).ker = Subgroup.connectedComponentOfOne KC := by
  classical
  let : Smooth (G.X.left ↘ Spec RR) := inferInstanceAs (Smooth G.X.hom)
  let : GeometricallyConnected (G.X.left ↘ Spec RR) :=
    inferInstanceAs (GeometricallyConnected G.X.hom)
  let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
  let : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (points ℝ G.X.left ℝ) :=
    realPointsChartedSpace G.X.left
  let : LieGroup (Chart G) ∞ (points ℝ G.X.left ℝ) := realPoints_lieGroup G.X.left
  let : IsTopologicalGroup (SR ⟶ G.X) := topologicalGroup_of_lieGroup (Chart G) ∞
  let : IsAlgebraicGroup G.X.left (Spec RR) := {
    toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
    toLocallyOfFiniteType := inferInstance }
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : (j).left.IsOver (Spec RR) := ⟨Over.w j⟩
  obtain ⟨n, F, Q, _, hRc, hRi, hRθ⟩ :=
    exists_faithful_cartanMatrix_of_compact_realForm_of_separates G.X.left ϑ hc
      (compactRealForm_separates_of_complexification_isDomain G.X.left ϑ hϑ
        (isDomain_complexification_of_geometricallyConnected G.X.left))
  let A := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  let ρ : (SR ⟶ G.X) →* Aˣ :=
    (MulAut.conj Q).toMonoidHom.comp (generalLinearRealPointHom G.X.left n F)
  have hρ : ContMDiff (Chart G) 𝓘(ℝ, A) ∞ ρ := TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ hRc
  have hρθ (x : SR ⟶ G.X) : (ρ (θ x) : A) = (↑((ρ x)⁻¹) : A)ᵀ := by
    rw [hreal]
    exact hRθ x
  obtain ⟨H, hH⟩ := exists_element_centralizer_eq_of_splitCartan a hab
  have hN (k : KC) : ∃ u ∈ Subgroup.connectedComponentOfOne (SR ⟶ G.X),
      u * (k : SR ⟶ G.X) ∈ KC ⊓ Subgroup.normalizer (TR : Set (SR ⟶ G.X)) := by
    obtain ⟨u, hu, hforward, hback⟩ := exists_compactIdentity_mul_lieAdjoint_preserves_cartan
      θ hs hi ρ hρ hRi hρθ a ha hab H hH k
    refine ⟨u, continuous_subtype_val.mapsTo_connectedComponent (1 : KC) hu, (KC).mul_mem u.property k.property, ?_⟩
    exact mem_realNormalizer_of_adjoint_preserves G P hP.1 hT a eA heA _ hforward hback
  let g (i : a.root) : SR ⟶ G.X := rot i (Real.pi / 2)
  obtain ⟨I, r, hr, hgen, _⟩ :=
    exists_generators_compactNormalizerQuotient_of_derived_coroot_reflections G P hP hT a eA heA
      (fun i ↦ φ i sl2E) (fun i ↦ (sl2Hom_imageTriple (φ i) (hφ i).2.1).e_ne_zero)
      (fun i ↦ (hφ i).2.2.2.1) χ hχ hχall hdχ KC g (fun i ↦ (rot i (Real.pi / 2)).property)
      (fun i ↦ normalizedQuarterRotation_lieAdjoint_cartan_derived_of_faithful ρ hρ hRi ha
        (hφ i) (hγ i) (f i) (hf i) (hdf i))
  have hr₀ (i : I) : (r i : SR ⟶ G.X) ∈ Subgroup.connectedComponentOfOne (SR ⟶ G.X) := by
    rw [hr i]
    change g i ∈ connectedComponent (1 : SR ⟶ G.X)
    have hpath : Continuous (fun t : ℝ ↦ ((rot i t : KC) : SR ⟶ G.X)) :=
      ((hφ i).1.comp (hγ i).1).continuous
    have h0 : ((rot i 0 : KC) : SR ⟶ G.X) = 1 := congrArg Subtype.val (hγ i).2.1
    have ht : Real.pi / 2 ∈ connectedComponent (0 : ℝ) := by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact Set.mem_univ _
    simpa only [g, h0] using hpath.mapsTo_connectedComponent 0 ht
  obtain ⟨hK, hK₀⟩ := cartanFixedSubgroup_connectedComponent_of_compact_realForm G ϑ hϑ θ hreal hc
  have hM := exists_compactCartan_mem_connectedComponent_of_normalizer_generators KC TR hK hN r hr₀ hgen
  let G₀ := Subgroup.connectedComponentOfOne (SR ⟶ G.X)
  let : G₀.Normal := connectedComponentOfOne_normal _
  let q := QuotientGroup.mk' G₀
  have hqM : Function.Surjective (q.comp (KC ⊓ TR).subtype) :=
    surjective_componentQuotient_of_meets_components _ hM
  have hqK : Function.Surjective (q.comp (KC).subtype) :=
    surjective_componentQuotient_of_meets_components KC hK
  have hcK : Continuous (q.comp (KC).subtype) :=
    QuotientGroup.continuous_mk.comp continuous_subtype_val
  let : CompactSpace ((SR ⟶ G.X) ⧸ G₀) := Function.Surjective.compactSpace hcK hqK
  let : LocallyConnectedSpace (SR ⟶ G.X) := ChartedSpace.locallyConnectedSpace
    (Fin (realPointsDimension G.X.left) → ℝ) (SR ⟶ G.X)
  let : DiscreteTopology ((SR ⟶ G.X) ⧸ G₀) :=
    QuotientGroup.discreteTopology (show IsOpen (G₀ : Set (SR ⟶ G.X)) from isOpen_connectedComponent)
  have hcomm (x y : (SR ⟶ G.X) ⧸ G₀) : Commute x y := by
    obtain ⟨m, rfl⟩ := hqM x
    obtain ⟨n, rfl⟩ := hqM y
    let J : (SR ⟶ (T).X) →* (SR ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op SR)).hom
    obtain ⟨s, hs⟩ := (mem_subgroupSchemePoints_iff G P SR _).mp m.property.2
    obtain ⟨t, ht⟩ := (mem_subgroupSchemePoints_iff G P SR _).mp n.property.2
    have hm : J s = (m : SR ⟶ G.X) := hs
    have hn : J t = (n : SR ⟶ G.X) := ht
    change Commute (q (m : SR ⟶ G.X)) (q (n : SR ⟶ G.X))
    rw [← hm, ← hn]
    exact (show Commute s t from realPoints_mul_comm T hT s t).map (q.comp J)
  refine ⟨hM, hqM, hqK, finite_of_compact_of_discrete, hcomm, ?_⟩
  ext k
  change q (k : SR ⟶ G.X) = 1 ↔ k ∈ connectedComponent (1 : KC)
  exact (QuotientGroup.eq_one_iff _).trans (hK₀ k)

end Langlands.RealCoveringGroups
