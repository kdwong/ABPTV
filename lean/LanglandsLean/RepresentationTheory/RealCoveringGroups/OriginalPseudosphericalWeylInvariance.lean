import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexNormalizerWeylGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedQuarterReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalWeylInvariance
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalWeylGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPseudosphericalRootFamily

/-! # Pseudospherical types for the original split Cartan -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori

namespace Langlands.RealCoveringGroups

section

open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator Pointwise

set_option quotPrecheck false

local notation "RR" => CommRingCat.of ℝ
local notation "SR" => specOver ℝ ℝ

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsSmooth
  originalCompactComponentsTopology originalCompactComponentsCharted
local notation "Chart" X:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X X))) → ℝ)
local notation "Tangent" X:arg => GroupLieAlgebra (Chart X) (SR ⟶ Grp.X X)
attribute [local instance] originalCompactComponentsLieGroup originalCompactComponentsT2
  finiteDimensionalGroupLieAlgebra originalCompactComponentsAlgClosure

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

end

open scoped CategoryTheory.MonObj ContDiff Manifold

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, Model Y)

open scoped RealGroupPoints
attribute [local instance] originalCompactComponentsAlgClosure

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]
variable (P : Subobject G)
local notation "T[" Q "]" => (Q : Grp (Over (Spec R)))
local notation "𝔤" => GroupLieAlgebra (Chart G) (S ⟶ G.X)
attribute [local instance] finiteDimensionalGroupLieAlgebra

variable (hP : IsGeometricMaximalTorus ℝ ℂ G P) (hT : IsSplitTorus ℝ T[P])
  (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
  (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom) (B : Subgroup (S ⟶ G.X))
  (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
  (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
    {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
  {E W : Type*} [Group E] [TopologicalSpace E] [T2Space E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [ChartedSpace W E] [LieGroup 𝓘(ℝ, W) ∞ E]
  (C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) E)
  (hC : IsLieGroupDoubleCover (IG := Chart G) (IE := 𝓘(ℝ, W)) C)

local notation "A" => borelThetaIntersection θ B
local notation "K" => cartanFixedSubgroup θ
local notation "Kt" => C.preimage K
local notation "M" => compactCartanIntersection θ B

open scoped Classical IsMulCommutative MonoidAlgebra commutatorElement in
include ϑ hϑ hθ hA hc hC in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
/-- Centrality and Weyl invariance for the prescribed original compact Cartan.

Blueprint: unitary_shimura.pseudospherical_weyl_invariance
-/
theorem exists_original_pseudospherical_centrality_and_weyl :
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth (T[P]).X.hom := hT.smooth
    let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
    let D := C.preimage M
    let p := preimageCover C M
    let TR := subgroupSchemePoints G P S
    ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A) (cK : ChartedSpace (Fin nK → ℝ) Kt),
      let := cA
      let := cK
      let IA := 𝓘(ℝ, Fin nA → ℝ)
      let IK := 𝓘(ℝ, Fin nK → ℝ)
      ∃ (hLA : LieGroup IA ∞ A) (hLK : LieGroup IK ∞ Kt) (hcomp : CompactSpace Kt),
        let := hLA
        let := hLK
        let := hcomp
        ∃ (a : LieSubalgebra ℝ 𝔤) (ha : a.IsCartanSubalgebra)
          (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
          (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
          let := ha
          ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤) (rot : a.root → ℝ → Kt)
            (χ : a.root → CharacterGroup R T[P]) (c : a.root → CocharacterGroup R T[P])
            (f : a.root → RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
            (F : a.root → (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E)
            (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
              C B K M θ hs hsi a φ rot)
            (hR' : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
              C B K (K ⊓ TR) θ hs hsi a φ rot),
            let m := prescribedRootElements hR
            let metaplectic α := IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := 𝓘(ℝ, W))
              sl2DoubleCover (F α)
            (∀ α, χ α ≠ (0 : T[P] ⟶ 𝔾ₘ R) ∧
              IsAlgebraicAdjointWeight G.X.left (T[P]).X.left P.arrow.hom.hom.left (χ α) (φ α sl2E)) ∧
            (∀ ξ : CharacterGroup R T[P], ξ ≠ (0 : T[P] ⟶ 𝔾ₘ R) →
              (∃ X : 𝔤, X ≠ 0 ∧
                IsAlgebraicAdjointWeight G.X.left (T[P]).X.left P.arrow.hom.hom.left ξ X) →
              ∃ α, χ α = ξ) ∧
            (∀ α, IsAlgebraicCoroot P.arrow (χ α) (c α)) ∧
            (∀ α, @Eq (Model G) (mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c α ≫ P.arrow))
              (1 : ℝˣ) (1 : ℝ)) (φ α sl2H)) ∧
            (∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f α)) ∧
            (∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
              @Eq (Model G) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f α) 1 X)
                (φ α (sl2TangentLieEquiv X))) ∧
            (∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, W) ∞ (F α)) ∧
            (∀ α, C.proj.comp (F α) = (f α).comp sl2DoubleCover.proj) ∧
            (∀ α, ¬ metaplectic α → m α ^ 2 = 1) ∧
            (∀ {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ D V),
              p.IsGenuine ρ → Representation.IsIrreducible ρ →
              (IsPseudosphericalMType hR ρ ↔ ∀ α, ¬ metaplectic α → ρ (m α) = 1)) ∧
            (Function.Bijective (realNormalizerQuotientToComplex G P hP.1 hT K)) ∧
            (∀ {V : Type*} [AddCommGroup V] [Module ℂ V]
              (ρ : Representation ℂ (C.preimage (K ⊓ TR)) V),
              (preimageCover C (K ⊓ TR)).IsGenuine ρ → IsPseudosphericalMType hR' ρ →
              ∀ (n : ↥(Kt ⊓ Subgroup.normalizer ((TR.comap C.proj : Subgroup E) : Set E))),
                Nonempty (Representation.Equiv ρ
                  (ρ.comp (compactNormalizerConj (TR.comap C.proj) Kt n).toMonoidHom))) ∧
            ∃ (hz : ∀ α, ¬ metaplectic α → m α ∈ Subgroup.center D),
              (∀ {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ D V)
                (centralChar : Subgroup.center D →* ℂˣ), p.IsGenuine ρ → Representation.IsIrreducible ρ →
                HasCentralCharacter ρ centralChar →
                (IsPseudosphericalMType hR ρ ↔
                  ∀ (α : a.root) (hα : ¬ metaplectic α), centralChar ⟨m α, hz α hα⟩ = 1)) := by
  classical
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (T[P]).X.hom := hT.smooth
  let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let : Smooth ((T[P]).X.left ↘ Spec R) := hT.smooth
  let : TopologicalSpace (points ℝ (T[P]).X.left ℝ) := realPointsTopology (T[P]).X.left
  let : ChartedSpace (Model T[P]) (points ℝ (T[P]).X.left ℝ) := realPointsChartedSpace (T[P]).X.left
  let : LieGroup (Chart T[P]) ∞ (points ℝ (T[P]).X.left ℝ) := realPoints_lieGroup (T[P]).X.left
  let : IsAlgebraicGroup G.X.left (Spec R) :=
    { toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
      toLocallyOfFiniteType := inferInstance }
  let : CompactSpace K :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
  let : IsTopologicalGroup (S ⟶ G.X) := topologicalGroup_of_lieGroup (Chart G) ∞
  let : IsTopologicalGroup E := topologicalGroup_of_lieGroup 𝓘(ℝ, W) ∞
  have hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)) := hC.isTopologicalDoubleCover
  let : Finite M := (compactCartanIntersection_finite_and_sq_eq_one G P hP.1 hT θ B hA).1
  let : Finite (C.preimage M) := finite_preimage_of_finite C M
  let J : (S ⟶ (T[P]).X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
  have hrange : A = J.range := hA
  have hcomm (x y : A) : Commute (x : S ⟶ G.X) (y : S ⟶ G.X) := by
    obtain ⟨p, hp⟩ := (show (x : S ⟶ G.X) ∈ J.range from hrange ▸ x.property)
    obtain ⟨q, hq⟩ := (show (y : S ⟶ G.X) ∈ J.range from hrange ▸ y.property)
    rw [← hp, ← hq]
    exact (show Commute p q from realPoints_mul_comm T[P] hT p q).map J
  obtain ⟨nA, nK, cA, cK, hLA, hLK, hcomp, a, ha, hs, hsi, eA, hi, hrad, hpos, hneg, heA,
    φ, rot, χ, c, f, F, hR, hχ, hχall, hχd, hcoroot, hd, hf, hdf, hF, hproj⟩ :=
    exists_original_pseudospherical_root_data G P hP hT ϑ hϑ θ hθ B hA hc C hC
  let := cA
  let := cK
  let := hLA
  let := hLK
  let := hcomp
  let := ha
  let := hrad
  let := hR.2.2.2.2.1
  let IA := 𝓘(ℝ, Fin nA → ℝ)
  let IK := 𝓘(ℝ, Fin nK → ℝ)
  let m := prescribedRootElements hR
  let metaplectic α := IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := 𝓘(ℝ, W))
    sl2DoubleCover (F α)
  have hcentral (α : a.root) (hα : ¬ metaplectic α) :=
    prescribedRootElements_sq_eq_one_and_mem_center_of_not_metaplectic
      hR hp hi f hf hdf F hproj hF hneg hcomm α hα
  let TR := subgroupSchemePoints G P S
  have hM : K ⊓ TR = M := by
    change K ⊓ subgroupSchemePoints G P S = A ⊓ K
    rw [← hA, inf_comm]
  have hR' : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
      C B K (K ⊓ TR) θ hs hsi a φ rot := hM.symm ▸ hR
  let : Finite (C.preimage (K ⊓ TR)) := hM.symm ▸ ‹Finite (C.preimage M)›
  let : GeometricallyConnected G.X.hom :=
    ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  obtain ⟨hbij, hweyl⟩ := original_pseudospherical_weyl_invariance G P C B θ hP hT hs hsi
    a eA heA hneg hcomm φ rot hR' f hf hdf χ hχ hχall hχd hp
  refine ⟨nA, nK, cA, cK, hLA, hLK, hcomp, a, ha, hs, hsi, φ, rot, χ, c, f, F, hR, hR',
    hχ, hχall, hcoroot, hd, hf, hdf, hF, hproj, fun α hα ↦ (hcentral α hα).1,
    ?_, hbij, hweyl, fun α hα ↦ (hcentral α hα).2, ?_⟩
  · intro V _ _ ρ hgen hirr
    exact (isPseudosphericalMType_iff_nonmetaplectic_eq_one hR hp hi f hf hdf F hproj hF ρ hgen).trans
      (and_iff_right hirr)
  · intro V _ _ ρ centralChar hgen hirr hcentralChar
    let := hirr
    have : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[C.preimage M] ρ.asModule
    have : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    rw [isPseudosphericalMType_iff_nonmetaplectic_eq_one hR hp hi f hf hdf F hproj hF ρ hgen,
      and_iff_right hirr]
    constructor
    · intro h α hα
      apply Units.ext
      apply smul_left_injective ℂ hv
      let z : Subgroup.center (C.preimage M) := ⟨m α, (hcentral α hα).2⟩
      change (centralChar z : ℂ) • v = (1 : ℂ) • v
      rw [← hcentralChar z v, show (z : C.preimage M) = m α from rfl, h α hα]
      simp only [Module.End.one_apply, one_smul]
    · intro h α hα
      ext v
      let z : Subgroup.center (C.preimage M) := ⟨m α, (hcentral α hα).2⟩
      change ρ (z : C.preimage M) v = v
      rw [hcentralChar z v, show centralChar z = 1 from h α hα]
      simp only [Units.val_one, one_smul]

end Langlands.RealCoveringGroups
