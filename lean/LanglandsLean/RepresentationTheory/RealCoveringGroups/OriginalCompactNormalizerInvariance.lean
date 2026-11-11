import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexNormalizerWeylGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedQuarterReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalWeylInvariance
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalWeylGeneration

/-! # Weyl invariance in the original covering normalizer -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator Pointwise

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

local notation "RR" => CommRingCat.of ℝ
local notation "SR" => specOver ℝ ℝ

local instance originalWeylOver (X : Grp (Over (Spec RR))) : X.X.left.Over (Spec RR) :=
  ⟨X.X.hom⟩
local instance originalWeylGrp (X : Grp (Over (Spec RR))) :
    GrpObj (X.X.left.asOver (Spec RR)) := X.grp
local instance originalWeylSmooth (X : Grp (Over (Spec RR))) [h : Smooth X.X.hom] :
    Smooth (X.X.left ↘ Spec RR) := h
local instance originalWeylTopology (X : Grp (Over (Spec RR))) :
    TopologicalSpace (SR ⟶ X.X) := realPointsTopology X.X.left
local instance originalWeylCharts (X : Grp (Over (Spec RR)))
    [IsAffine X.X.left] [Smooth X.X.hom] :
    ChartedSpace (Fin (realPointsDimension X.X.left) → ℝ) (SR ⟶ X.X) :=
  realPointsChartedSpace X.X.left
local notation "Chart" X:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X X))) → ℝ)
local notation "Tangent" X:arg => GroupLieAlgebra (Chart X) (SR ⟶ Grp.X X)
local instance originalWeylLie (X : Grp (Over (Spec RR)))
    [IsAffine X.X.left] [Smooth X.X.hom] :
    LieGroup (Chart X) ∞ (SR ⟶ X.X) := realPoints_lieGroup X.X.left
local instance originalWeylMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance originalWeylT2 (X : Grp (Over (Spec RR))) [IsAffine X.X.left] :
    T2Space (SR ⟶ X.X) := realPoints_t2Space X.X.left
local instance originalWeylFiniteDimensional (X : Grp (Over (Spec RR)))
    [IsAffine X.X.left] [Smooth X.X.hom] : FiniteDimensional ℝ (Tangent X) := by
  change FiniteDimensional ℝ (Fin (realPointsDimension X.X.left) → ℝ)
  infer_instance
local instance originalWeylAlgebraicGroup (X : Grp (Over (Spec RR)))
    [IsAffine X.X.left] [Smooth X.X.hom] : IsAlgebraicGroup X.X.left (Spec RR) := inferInstance
local instance originalCompactNormalizerComplexAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

variable (G : Grp (Over (Spec RR))) (P : Subobject G)
  [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
  [IsAffine (Subobject.underlying.obj P).X.left] [Smooth (Subobject.underlying.obj P).X.hom]

local notation "T" => (P : Grp (Over (Spec RR)))
local notation "j" => P.arrow.hom.hom
local notation "TR" => subgroupSchemePoints G P SR
local notation "NR" => Subgroup.normalizer (TR : Set (SR ⟶ G.X))

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (C : RealCoveringGroup.AlgebraicDoubleCover (SR ⟶ G.X) E)
  (B : Subgroup (SR ⟶ G.X)) (θ : MulAut (SR ⟶ G.X))

local notation "K" => cartanFixedSubgroup θ
local notation "M" => (cartanFixedSubgroup θ ⊓ TR)
local notation "Ñ" => ↥((K).comap C.proj ⊓ Subgroup.normalizer ((TR).comap C.proj))

variable {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK}
  [ChartedSpace HK (C.preimage (cartanFixedSubgroup θ))]
  [LieGroup IK ∞ (C.preimage (cartanFixedSubgroup θ))]
  [CompactSpace (C.preimage (cartanFixedSubgroup θ))]
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA] [TopologicalSpace HA]
  {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full compact normalizer quotient identifies with the algebraic Weyl
group, and every element of the covering normalizer fixes the class of an
irreducible genuine pseudospherical type. The comparisons concern the
original split Cartan and the prescribed normalized rotations.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem original_pseudospherical_weyl_invariance
    [HasCentralRadical ℝ (Tangent G)]
    (hP : IsGeometricMaximalTorus ℝ ℂ G P) (hT : IsSplitTorus ℝ T)
    (hθ : ContMDiff (Chart G) (Chart G) ∞ θ)
    (hθi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    (eA : Tangent T ≃ₗ[ℝ] a)
    (heA : let r : (SR ⟶ (T).X) →* (SR ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op SR)).hom
      ∀ v : Tangent T, (eA v : Tangent G) =
        LieGroups.homLieDifferential (I := Chart T) (J := Chart G) r v)
    (ha : ∀ x : a, mulAutDifferential θ hθ hθi (x : Tangent G) = -(x : Tangent G))
    (hAcomm : ∀ x y : borelThetaIntersection θ B, Commute (x : SR ⟶ G.X) (y : SR ⟶ G.X))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent G)
    (rot : a.root → ℝ → C.preimage K)
    (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA) C B K M θ hθ hθi a φ rot)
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
    (hdχ : ∀ (i : a.root) (v : Tangent T), characterTangentFunctional T (χ i) v = i.1 (eA v))
    (hp : IsCoveringMap (C.proj : E → (SR ⟶ G.X))) [Finite (C.preimage M)] :
    Function.Bijective (realNormalizerQuotientToComplex G P hP.1 hT K) ∧
    ∀ {V : Type*} [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (C.preimage M) V),
      (preimageCover C M).IsGenuine ρ → IsPseudosphericalMType hR ρ → ∀ n : Ñ,
      Nonempty (Representation.Equiv ρ
        (ρ.comp (compactNormalizerConj ((TR).comap C.proj) ((K).comap C.proj) n).toMonoidHom)) := by
  classical
  let : IsTriangularizable ℝ a (Tangent G) := hR.2.2.2.2.1
  let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
  let : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (points ℝ G.X.left ℝ) :=
    realPointsChartedSpace G.X.left
  obtain ⟨d, F, hF⟩ := exists_closedImmersion_generalLinear (k := ℝ) G.X.left
  let F' : G ⟶ TauCeti.GeneralLinear.groupScheme ℝ d := F
  let : IsClosedImmersion F'.hom.hom.left := hF
  let A := Matrix (Fin d) (Fin d) ℝ
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  let R : (SR ⟶ G.X) →* Aˣ := generalLinearRealPointHom G.X.left d F'
  have hRs : ContMDiff (Chart G) 𝓘(ℝ, A) ∞ R :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom R (continuous_generalLinearRealPointHom G.X.left d F')
  have hRi : Function.Injective R := injective_generalLinearRealPointHom G.X.left d F'
  let g (i : a.root) := C.proj (rot i (Real.pi / 2) : E)
  let hφ (i : a.root) := (hR.2.2.2.2.2 i).1
  let hrot (i : a.root) := (hR.2.2.2.2.2 i).2.1
  obtain ⟨I, r, hr, hgen, hbij⟩ :=
    exists_generators_compactNormalizerQuotient_of_derived_coroot_reflections G P hP hT a eA heA
      (fun i ↦ φ i sl2E) (fun i ↦ (sl2Hom_imageTriple (φ i) (hφ i).2.1).e_ne_zero)
      (fun i ↦ (hφ i).2.2.2.1) χ hχ hχall hdχ K g (fun i ↦ (rot i (Real.pi / 2)).property)
      (fun i ↦ normalizedQuarterRotation_lieAdjoint_cartan_derived_of_faithful R hRs hRi ha
        (hφ i) (hrot i) (f i) (hf i) (hdf i))
  refine ⟨hbij, ?_⟩
  intro V _ _ ρ hρ hps n
  let s (i : I) : Ñ := ⟨(rot i (Real.pi / 2) : E)⁻¹,
    ((K).comap C.proj).inv_mem (rot i (Real.pi / 2)).property, by
      rw [← Subgroup.comap_normalizer_eq_of_surjective TR C.surjective]
      change C.proj ((rot i (Real.pi / 2) : E)⁻¹) ∈ NR
      rw [map_inv]
      exact (NR).inv_mem (show g i ∈ NR from hr i ▸ (r i).property.2)⟩
  have hs (i : I) : C.proj (s i : E) = ((r i)⁻¹ : ↥(K ⊓ NR)).val := by
    change C.proj ((rot i (Real.pi / 2) : E)⁻¹) = (r i).val⁻¹
    rw [map_inv, hr i]
  let q := QuotientGroup.mk' ((TR).subgroupOf (K ⊓ NR))
  have hinv : (Set.range fun i ↦ q ((r i)⁻¹)) = (Set.range fun i ↦ q (r i))⁻¹ := by
    simp only [Set.inv_range, map_inv]
  have hg : Subgroup.closure (Set.range fun i ↦ q ((r i)⁻¹)) = ⊤ :=
    (congrArg Subgroup.closure hinv).trans ((Subgroup.closure_inv _).trans hgen)
  refine nonempty_equiv_comp_of_coveringNormalizer_generators C.proj C.surjective TR K ρ
    s (fun i ↦ (r i)⁻¹) hs hg ?_ n
  intro i
  exact nonempty_equiv_comp_rootRotation_pi_div_two_inv hR hp (hφ i).1 ha hAcomm ρ hρ hps i

end Langlands.RealCoveringGroups
