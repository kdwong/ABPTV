import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelKernelProductFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricSpecifiedSphericalComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviComponentFactorization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviComponentIsogeny
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalNormalizedInducingDuality
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalBorelLogarithmComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactCartanCenter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitLinearRootData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootRelations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsSmoothMatrixRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitTorusPositiveCartan

/-! # The Borel normalization of an original simple Levi factor -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieGroups LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj Classical ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

local notation "S" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "RP" G:arg => (pt ⟶ Grp.X G)
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (RP G)
local notation "SL" => RealCoveringGroup.RealSL 2
local notation "IS" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local notation "sl" => SpecialLinear.sl (Fin 2) ℝ

attribute [local instance] originalComponentIsogenyOver originalComponentIsogenyGrp
  originalComponentIsogenyTopology originalComponentIsogenySmooth originalComponentIsogenyAlgebraicGroup
  originalComponentIsogenyConnected originalComponentIsogenyCharts
  originalComponentIsogenyLieGroup originalComponentIsogenyT2
  originalComponentIsogenyRegularity originalComponentIsogenyTopologicalGroup
  cartanMatrixCompleteSpace cartanMatrixUnitsChartedSpace
attribute [local instance 100] LieRing.ofAssociativeRing

local instance simpleFactorBorel_isAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

local instance leviFactorTangentFiniteDimensional {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

section SpecifiedBorel

variable (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
  [hGconnected : GeometricallyConnected G.X.hom]
  (T B : Subobject G) (θ : MulAut (RP G))
  (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra] (Y : a)

set_option quotPrecheck false in
local notation "Q" => subgroupSchemePoints G B pt
set_option quotPrecheck false in
local notation "K" => cartanFixedSubgroup θ
set_option quotPrecheck false in
local notation "V" => Model (T : Grp (Over S))

/-- The normalization of a simple-factor Borel uses the actual
subgroup charts, multiplication by the compact subgroup, the
finite Cartan projection and the logarithm of the positive split
Cartan. All its differential identities refer to these same maps.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
structure OriginalLeviBorelNormalization (EB EK : Type)
    [IsAffine (T : Grp (Over S)).X.left] [Smooth (T : Grp (Over S)).X.hom]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EB Q] [LieGroup 𝓘(ℝ, EB) ∞ Q]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K] where
  borelSmooth : ContMDiff 𝓘(ℝ, EB) (Chart G) ∞ (Q).subtype
  compactSmooth : ContMDiff 𝓘(ℝ, EK) (Chart G) ∞ (K).subtype
  borelDifferentialInjective : Function.Injective (homLieHom (Q).subtype borelSmooth)
  borelTangentImage : (homLieHom (Q).subtype borelSmooth).toLinearMap.range =
    a.toSubmodule ⊔ ⨆ α : {α : a.root // 0 < α.val Y}, (rootSpace a α.val.val).toSubmodule
  coordinates : a ≃ₗ[ℝ] V
  retraction : Q →* ↥(Q ⊓ K)
  logarithm : Q →* Multiplicative V
  retractionContinuous : Continuous retraction
  retractionFixesCartan : ∀ x : ↥(Q ⊓ K), retraction (Subgroup.inclusion inf_le_left x) = x
  kernelContractible : ContractibleSpace retraction.ker
  kernelSimplyConnected : SimplyConnectedSpace retraction.ker
  kernelLocallyPathConnected : LocallyPathConnectedSpace retraction.ker
  borelFactor : RP G → Q
  compactFactor : RP G → K
  borelFactorSmooth : ContMDiff (Chart G) 𝓘(ℝ, EB) ∞ borelFactor
  compactFactorSmooth : ContMDiff (Chart G) 𝓘(ℝ, EK) ∞ compactFactor
  product : ∀ g, (borelFactor g : RP G) * (compactFactor g : RP G) = g ∧ retraction (borelFactor g) = 1
  logarithmSmooth : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, V) ∞ (fun b : Q ↦ (logarithm b).toAdd)
  logarithmDifferential :
    ∀ (X : GroupLieAlgebra 𝓘(ℝ, EB) Q) (hX : homLieHom (Q).subtype borelSmooth X ∈ a),
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, V) (fun b : Q ↦ (logarithm b).toAdd) 1 X =
        coordinates ⟨homLieHom (Q).subtype borelSmooth X, hX⟩
  logarithmDifferentialSurjective :
    Function.Surjective (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, V) (fun b : Q ↦ (logarithm b).toAdd) 1)
  logarithmTrace : ∀ X : GroupLieAlgebra 𝓘(ℝ, EB) Q,
    let roots := (Finset.univ.filter (fun α : a.root ↦ 0 < α.val Y)).image
      (fun α ↦ (α.val : a →ₗ[ℝ] ℝ).comp coordinates.symm.toLinearMap)
    (∑ α ∈ roots, α) (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, V) (fun b : Q ↦ (logarithm b).toAdd) 1 X) =
      LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ X)
  centerFinite : Finite (Subgroup.center (RP G))
  center_le_compact : Subgroup.center (RP G) ≤ K
  geometric : IsOriginalGeometricBorelFactorization G T B θ a Y coordinates retraction logarithm

include hGconnected in
set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
set_option maxHeartbeats 4200000 in
/-- Construct the original Borel normalization of a split factor from
its geometric Borel and its prescribed positive roots. The same
retraction and logarithm are used in the geometric spherical comparison
and in the normalized Levi formula.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_originalLeviBorelNormalization
    [IsKilling ℝ (Tangent G)] [HasCentralRadical ℝ (Tangent G)]
    [IsTriangularizable ℝ a (Tangent G)] [LieModule.IsFaithful ℝ (Tangent G) (Tangent G)]
    (hT : IsGeometricMaximalTorus ℝ ℂ G T)
    (hSplit : IsSplitTorus ℝ (T : Grp (Over S))) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (hTB : T ≤ B)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hA : borelThetaIntersection θ Q = subgroupSchemePoints G T pt)
    (hY : ∀ α : a.root, α.val Y ≠ 0)
    (f : a.root → SL →* RP G) (φ : a.root → sl →ₗ⁅ℝ⁆ Tangent G)
    (hf : ∀ α, ContMDiff IS (Chart G) ∞ (f α)) (hfn : ∀ α, f α ≠ 1)
    (hdφ : ∀ α (X : GroupLieAlgebra IS SL),
      homLieDifferential (I := IS) (J := Chart G) (f α) X = φ α (sl2TangentLieEquiv X))
    (hE : ∀ α, φ α sl2E ∈ rootSpace a (α.val : a → ℝ))
    (hF : ∀ α, φ α sl2F ∈ rootSpace a (-(α.val : a → ℝ)))
    {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (ρ : RP G →* Rˣ) (hρ : ContMDiff (Chart G) 𝓘(ℝ, R) ∞ ρ)
    (hρi : Function.Injective (homLieDifferential (I := Chart G) (J := 𝓘(ℝ, R)) ρ)) :
    let A := (T : Grp (Over S))
    let B₀ := (B : Grp (Over S))
    let hBclosed := isClosedSubgroupScheme_of_geometricBorel G B hB
    let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
    let : IsClosedImmersion B.arrow.hom.hom.left := hBclosed
    let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : IsAffine B₀.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
    let : Smooth A.X.hom := hSplit.smooth
    let : Smooth B₀.X.hom := (smooth_geometricallyConnected_of_geometricBorel G B hB).1
    (homLieDifferential (I := Chart A) (J := Chart G)
      (realGroupHom T.arrow)).toLinearMap.range = a.toSubmodule →
    (homLieDifferential (I := Chart B₀) (J := Chart G)
      (realGroupHom B.arrow)).toLinearMap.range =
      a.toSubmodule ⊔ ⨆ α : {α : a.root // 0 < α.val Y}, (rootSpace a α.val.val).toSubmodule →
    ∃ (nB nK : ℕ) (cB : ChartedSpace (Fin nB → ℝ) Q) (cK : ChartedSpace (Fin nK → ℝ) K),
      letI := cB
      letI := cK
      ∃ (lB : LieGroup 𝓘(ℝ, Fin nB → ℝ) ∞ Q) (lK : LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ K),
        letI := lB
        letI := lK
        CompactSpace K ∧ Nonempty (OriginalLeviBorelNormalization G T B θ a Y (Fin nB → ℝ) (Fin nK → ℝ)) := by
  classical
  intro A B₀ hBclosed iT iB aT aB sT sB hTor hPos
  letI := iT
  letI := iB
  letI := aT
  letI := aB
  letI := sT
  letI := sB
  let : GeometricallyConnected B₀.X.hom := (smooth_geometricallyConnected_of_geometricBorel G B hB).2
  let : CompactSpace K :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hreal hc
  obtain ⟨nB, cB, lB, hBi, hBd⟩ := exists_lieGroup_subgroupSchemeRealPoints G B hBclosed sB
  obtain ⟨nK, cK, lK, hKs, _⟩ := exists_lieGroup_cartanFixedSubgroup G ϑ hϑ θ hreal
  letI := cB
  letI := cK
  letI := lB
  letI := lK
  let : CompleteSpace (Fin nB → ℝ) := FiniteDimensional.complete ℝ _
  let : CompleteSpace (Model G) := FiniteDimensional.complete ℝ _
  obtain ⟨Y₀, _, s, p, hs, hsp, m₀, logA, hm₀, hlog, hfactor, _, _, _, hImage₀, hret₀,
    hcontract, hsim, hlocal, b, k, hb, hk, hBK, _⟩ :=
      exists_geometricBorel_smooth_product_factors_with_kernel_topology
        B T hB hBclosed hT.1 hSplit hTB a hTor f φ hf hfn hdφ hE hF ϑ hϑ θ hreal hc hA
        (EB := Fin nB → ℝ) (EK := Fin nK → ℝ)
  have hImage :
      (homLieHom (Q).subtype hBi).toLinearMap.range =
        a.toSubmodule ⊔ ⨆ α : {α : a.root // 0 < α.val Y}, (rootSpace a α.val.val).toSubmodule :=
    (originalRealSubgroup_realDifferential_range G B hBclosed hBi).symm.trans hPos
  obtain ⟨c, hc₀, hLogCartan⟩ := exists_geometricBorel_full_cartan_logarithm_differential
    B T hBclosed hT.1 hSplit a hTor θ hA s p hs hsp m₀ logA hBi hlog hfactor
  let iQ := homLieHom (Q).subtype hBi
  have hsurj := surjective_mfderiv_of_cartan_coordinates 𝓘(ℝ, Fin nB → ℝ)
    iQ.toLinearMap a.toSubmodule (by rw [hImage]; exact le_sup_left) c logA hLogCartan
  let positive := Finset.univ.filter (fun α : a.root ↦ 0 < α.val Y)
  have hImage' : iQ.toLinearMap.range =
      a.toSubmodule ⊔ ⨆ α : {α : a.root // α ∈ positive}, (rootSpace a α.val.val).toSubmodule := by
    let e : {α : a.root // 0 < α.val Y} ≃ {α : a.root // α ∈ positive} :=
      Equiv.subtypeEquivRight (fun α ↦ by simp [positive])
    dsimp only [iQ]
    rw [hImage]
    exact congrArg (fun M : Submodule ℝ (Tangent G) ↦ a.toSubmodule ⊔ M)
      (e.iSup_congr (fun _ ↦ rfl))
  have htrace (X : GroupLieAlgebra 𝓘(ℝ, Fin nB → ℝ) Q) :=
    originalBorel_logarithmic_root_sum_eq_trace_ad 𝓘(ℝ, Fin nB → ℝ) (Chart G)
      (Q).subtype hBi (hBd 1) ρ hρ hρi a positive c logA hlog hImage' hLogCartan X
  let e := MulEquiv.subgroupCongr (compactCartanIntersection_eq θ Q)
  let m := e.toMonoidHom.comp m₀
  have he : Continuous e := continuous_subtype_val.subtype_mk _
  have hm : Continuous m := he.comp hm₀
  have hret (z : ↥(Q ⊓ K)) : m (Subgroup.inclusion inf_le_left z) = z := by
    change e (m₀ (Subgroup.inclusion ((compactCartanIntersection_eq θ Q).le.trans inf_le_left)
      (e.symm z))) = z
    rw [hret₀, e.apply_symm_apply]
  have hker : m.ker = m₀.ker := MonoidHom.ker_comp_of_injective m₀ e.toMonoidHom e.injective
  let : GeometricallyConnected (G.X.left ↘ S) := hGconnected
  have hZ := center_le_compactCartanIntersection_of_faithful_lie G ϑ hϑ θ hreal T hT.1 hSplit Q hA
    (center_le_splitTorus_points_of_regularCartan G T hT.1 hSplit a hTor Y hY)
  let : Finite (compactCartanIntersection θ Q) :=
    (compactCartanIntersection_finite_and_sq_eq_one G T hT.1 hSplit θ Q hA).1
  have hZF : Finite (Subgroup.center (RP G)) :=
    Finite.of_injective (Subgroup.inclusion hZ) (Subgroup.inclusion_injective hZ)
  refine ⟨nB, nK, cB, cK, lB, lK, inferInstance, ⟨{
    borelSmooth := hBi
    compactSmooth := hKs
    borelDifferentialInjective := hBd 1
    borelTangentImage := hImage
    coordinates := c
    retraction := m
    logarithm := logA
    retractionContinuous := hm
    retractionFixesCartan := hret
    kernelContractible := hker.symm ▸ hcontract
    kernelSimplyConnected := hker.symm ▸ hsim
    kernelLocallyPathConnected := hker.symm ▸ hlocal
    borelFactor := b
    compactFactor := k
    borelFactorSmooth := hb
    compactFactorSmooth := hk
    product := fun g ↦ ⟨(hBK g).1, by change e (m₀ (b g)) = 1; rw [(hBK g).2.1, map_one]⟩
    logarithmSmooth := hlog
    logarithmDifferential := hLogCartan
    logarithmDifferentialSurjective := hsurj
    logarithmTrace := htrace
    centerFinite := hZF
    center_le_compact := fun _ hz ↦ (hZ hz).2
    geometric := ⟨hT, hSplit, hB, hTB, hA, ⟨ϑ, hϑ, hreal, hc⟩,
      ⟨s, p, hPos, hc₀, hs, hsp, hfactor⟩⟩ }⟩⟩

/-- The geometric data for the prescribed positive Borel of a split simple group.
The torus and Borel tangent images are expressed in the prescribed Cartan.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
structure OriginalSimpleFactorBorelDatum : Prop where
  maximalTorus : IsGeometricMaximalTorus ℝ ℂ G T
  splitTorus : IsSplitTorus ℝ (T : Grp (Over S))
  borel : IsGeometricBorelSubgroup ℝ ℂ G B
  torus_le_borel : T ≤ B
  cartanIntersection : borelThetaIntersection θ Q = subgroupSchemePoints G T pt
  compactRealForm : ∃ ϑ : G ⟶ G, ϑ ≫ ϑ = 𝟙 G ∧
    (∀ x : RP G, θ x = x ≫ ϑ.hom.hom) ∧
    @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z}
  regular : ∀ α : a.root, α.val Y ≠ 0
  torusImage :
    let A : Grp (Over S) := ↑T
    let : IsClosedImmersion T.arrow.hom.hom.left := maximalTorus.1
    let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : Smooth A.X.hom := splitTorus.smooth
    (homLieDifferential (I := Chart A) (J := Chart G)
      (realGroupHom T.arrow)).toLinearMap.range = a.toSubmodule
  borelImage :
    let B₀ : Grp (Over S) := ↑B
    let : IsClosedImmersion B.arrow.hom.hom.left := isClosedSubgroupScheme_of_geometricBorel G B borel
    let : IsAffine B₀.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
    let : Smooth B₀.X.hom := (smooth_geometricallyConnected_of_geometricBorel G B borel).1
    (homLieDifferential (I := Chart B₀) (J := Chart G)
      (realGroupHom B.arrow)).toLinearMap.range =
      a.toSubmodule ⊔ ⨆ α : {α : a.root // 0 < α.val Y}, (rootSpace a α.val.val).toSubmodule

set_option backward.isDefEq.respectTransparency false in
/-- The Lie group structures and the Borel normalization for the same
prescribed split factor.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
structure OriginalSimpleFactorBorelRealization
    [IsAffine (T : Grp (Over S)).X.left] [Smooth (T : Grp (Over S)).X.hom]
    [IsKilling ℝ (Tangent G)] where
  borelDimension : ℕ
  compactDimension : ℕ
  borelChart : ChartedSpace (Fin borelDimension → ℝ) Q
  compactChart : ChartedSpace (Fin compactDimension → ℝ) K
  borelGroup :
    letI := borelChart
    LieGroup 𝓘(ℝ, Fin borelDimension → ℝ) ∞ Q
  compactGroup :
    letI := compactChart
    LieGroup 𝓘(ℝ, Fin compactDimension → ℝ) ∞ K
  compact : CompactSpace K
  involutionSmooth : ContMDiff (Chart G) (Chart G) ∞ θ
  inverseInvolutionSmooth : ContMDiff (Chart G) (Chart G) ∞ θ.symm
  cartanInvolution : IsCartanInvolution (mulAutDifferential θ involutionSmooth inverseInvolutionSmooth)
  negatesCartan : ∀ x : a, mulAutDifferential θ involutionSmooth inverseInvolutionSmooth
    (x : Tangent G) = -(x : Tangent G)
  rootLieHom : a.root → sl →ₗ⁅ℝ⁆ Tangent G
  rootHom : a.root → SL →* RP G
  rootLieHomNonzero : ∀ α, rootLieHom α ≠ 0
  upperWeight : ∀ α, rootLieHom α sl2E ∈ weightSpace (Tangent G) (α.val : a → ℝ)
  upperRoot : ∀ α, rootLieHom α sl2E ∈ rootSpace a (α.val : a → ℝ)
  lowerRoot : ∀ α, rootLieHom α sl2F ∈ rootSpace a (-(α.val : a → ℝ))
  rootInvolution : ∀ α X, rootLieHom α (sl2NegativeTranspose X) =
    mulAutDifferential θ involutionSmooth inverseInvolutionSmooth (rootLieHom α X)
  rootHomSmooth : ∀ α, ContMDiff IS (Chart G) ∞ (rootHom α)
  rootHomDifferential : ∀ α (X : GroupLieAlgebra IS SL),
    homLieDifferential (I := IS) (J := Chart G) (rootHom α) X =
      rootLieHom α (sl2TangentLieEquiv X)
  matrixDimension : ℕ
  faithfulRepresentation : RP G →* (Matrix (Fin matrixDimension) (Fin matrixDimension) ℝ)ˣ
  faithfulRepresentationSmooth :
    letI : CompleteSpace (Matrix (Fin matrixDimension) (Fin matrixDimension) ℝ) :=
      cartanMatrixCompleteSpace
    letI : ChartedSpace (Matrix (Fin matrixDimension) (Fin matrixDimension) ℝ)
        (Matrix (Fin matrixDimension) (Fin matrixDimension) ℝ)ˣ := cartanMatrixUnitsChartedSpace
    ContMDiff (Chart G) 𝓘(ℝ, Matrix (Fin matrixDimension) (Fin matrixDimension) ℝ) ∞ faithfulRepresentation
  faithfulRepresentationInjective : Function.Injective faithfulRepresentation
  faithfulRepresentationDifferentialInjective :
    letI : CompleteSpace (Matrix (Fin matrixDimension) (Fin matrixDimension) ℝ) :=
      cartanMatrixCompleteSpace
    letI : ChartedSpace (Matrix (Fin matrixDimension) (Fin matrixDimension) ℝ)
        (Matrix (Fin matrixDimension) (Fin matrixDimension) ℝ)ˣ := cartanMatrixUnitsChartedSpace
    Function.Injective (homLieHom faithfulRepresentation faithfulRepresentationSmooth)
  normalization :
    letI := borelChart
    letI := compactChart
    letI := borelGroup
    letI := compactGroup
    OriginalLeviBorelNormalization G T B θ a Y (Fin borelDimension → ℝ) (Fin compactDimension → ℝ)
  positiveCartan : Multiplicative V →* RP G
  positiveCartanInjective : Function.Injective positiveCartan
  positiveCartanExp : ∀ x : V,
    letI := borelChart
    letI := compactChart
    letI := borelGroup
    letI := compactGroup
    positiveCartan (Multiplicative.ofAdd x) =
      lieGroupExp (I := Chart G) (normalization.coordinates.symm x : Tangent G)

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
set_option maxHeartbeats 5600000 in
/-- Integrate the roots of the prescribed split torus and construct the
inducing maps from the geometric Borel. The split Cartan is identified
by the image of the differential of the given torus inclusion.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
def originalSimpleFactorBorelRealization
    [IsKilling ℝ (Tangent G)] [IsTriangularizable ℝ a (Tangent G)]
    (h : OriginalSimpleFactorBorelDatum G T B θ a Y) :
    let : IsClosedImmersion T.arrow.hom.hom.left := h.maximalTorus.1
    let : IsAffine (T : Grp (Over S)).X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : Smooth (T : Grp (Over S)).X.hom := h.splitTorus.smooth
    OriginalSimpleFactorBorelRealization G T B θ a Y := by
  classical
  apply Classical.choice
  obtain ⟨ϑ, hϑ, hreal, hc⟩ := h.compactRealForm
  let A := (T : Grp (Over S))
  let : IsClosedImmersion T.arrow.hom.hom.left := h.maximalTorus.1
  let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : Smooth A.X.hom := h.splitTorus.smooth
  let j := realGroupHom T.arrow
  obtain ⟨nK₀, cK₀, lK₀, _, hs, hi, _, a₀, ha₀, htri₀, eT, heT, hneg, _,
      φ, _, f, _, _, hφ, _, hf, hdf, _⟩ :=
    exists_original_splitLinear_root_data G T θ h.maximalTorus h.splitTorus ϑ hϑ hreal hc Q
      h.cartanIntersection
  letI := cK₀
  letI := lK₀
  letI := ha₀
  letI := htri₀
  have hTor₀ : (homLieDifferential (I := Chart A) (J := Chart G) j).toLinearMap.range =
      a₀.toSubmodule := by
    ext X
    constructor
    · rintro ⟨Z, rfl⟩
      exact (heT Z) ▸ (eT Z).property
    · intro hX
      obtain ⟨Z, hZ⟩ := eT.surjective ⟨X, hX⟩
      exact ⟨Z, (heT Z).symm.trans (congrArg Subtype.val hZ)⟩
  have hCartan : a₀ = a := LieSubalgebra.toSubmodule_injective (hTor₀.symm.trans h.torusImage)
  subst a₀
  have hfn (α : a.root) : f α ≠ 1 := by
    intro htrivial
    apply (hφ α).2.1
    apply LieHom.ext
    intro X
    obtain ⟨Z, rfl⟩ := sl2TangentLieEquiv.surjective X
    have hd := hdf α Z
    rw [htrivial] at hd
    change mfderiv IS (Chart G) (fun _ : SL ↦ (1 : RP G)) 1 Z = _ at hd
    rw [mfderiv_const] at hd
    exact hd.symm
  have hE (α : a.root) : φ α sl2E ∈ rootSpace a (α.val : a → ℝ) :=
    weightSpace_le_genWeightSpace (Tangent G) _ (hφ α).2.2.2.1
  have hF (α : a.root) : φ α sl2F ∈ rootSpace a (-(α.val : a → ℝ)) :=
    mem_rootSpace_sl2F_of_involution a (mulAutDifferential θ hs hi) hneg (α.val : a → ℝ)
      (φ α) (hφ α).2.2.2.1 (hφ α).2.2.2.2.2
  let : GeometricallyConnected (G.X.left ↘ S) := inferInstanceAs (GeometricallyConnected G.X.hom)
  let : Smooth (G.X.left ↘ S) := inferInstanceAs (Smooth G.X.hom)
  obtain ⟨dθ, hdθ, _, hCartanPos, hrad⟩ :=
    exists_derived_cartanForm_posDef_of_compact_realForm G ϑ hϑ θ hreal hc
  have hInvolutive : Function.Involutive θ := by
    intro x
    rw [hreal, hreal, Category.assoc, ← Grp.comp_hom_hom, hϑ,
      Grp.id_hom_hom, Category.comp_id]
  have hCartanInvolution : IsCartanInvolution (mulAutDifferential θ hs hi) := by
    apply isCartanInvolution_of_posDef_derived
    · exact mfderiv_one_involutive θ hs hInvolutive
    · rw [show mulAutDifferential θ hs hi = dθ from LieEquiv.ext fun x ↦ (hdθ x).symm]
      exact hCartanPos
  let : CompleteSpace (Model G) := FiniteDimensional.complete ℝ _
  let : IsTopologicalGroup (RP G) := topologicalGroup_of_lieGroup (Chart G) ∞
  let : HasCentralRadical ℝ (Tangent G) := hrad
  obtain ⟨n, ρ, hρi, hρ⟩ := exists_faithful_smooth_realMatrixRepresentation G
  let Mat := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace Mat := cartanMatrixCompleteSpace
  let : ChartedSpace Mat Matˣ := cartanMatrixUnitsChartedSpace
  let : Finite ρ.ker := by rw [ρ.ker_eq_bot_iff.mpr hρi]; infer_instance
  have hρd : Function.Injective (homLieDifferential (I := Chart G) (J := 𝓘(ℝ, Mat)) ρ) :=
    injective_mfderiv_of_finite_ker ρ hρ
  obtain ⟨nB, nK, cB, cK, lB, lK, hcK, ⟨normalization⟩⟩ :=
    exists_originalLeviBorelNormalization G T B θ a Y h.maximalTorus h.splitTorus h.borel
      h.torus_le_borel ϑ hϑ hreal hc h.cartanIntersection h.regular f φ hf hfn
      (fun α X ↦ hdf α X) hE hF ρ hρ hρd h.torusImage h.borelImage
  letI := cB
  letI := cK
  letI := lB
  letI := lK
  obtain ⟨_, _, _, hcoord, _, _, _⟩ := normalization.geometric.torusProjection
  obtain ⟨positive, hpositive, _, hexp, _⟩ :=
    exists_original_splitTorus_positiveCartan A h.splitTorus j
      (subgroupSchemePoints_injective G T pt)
      (realGroupHom_smooth T.arrow) a normalization.coordinates hcoord
  exact ⟨{
    borelDimension := nB
    compactDimension := nK
    borelChart := cB
    compactChart := cK
    borelGroup := lB
    compactGroup := lK
    compact := hcK
    involutionSmooth := hs
    inverseInvolutionSmooth := hi
    cartanInvolution := hCartanInvolution
    negatesCartan := hneg
    rootLieHom := φ
    rootHom := f
    rootLieHomNonzero := fun α ↦ (hφ α).2.1
    upperWeight := fun α ↦ (hφ α).2.2.2.1
    upperRoot := hE
    lowerRoot := hF
    rootInvolution := fun α ↦ (hφ α).2.2.2.2.2
    rootHomSmooth := hf
    rootHomDifferential := fun α X ↦ hdf α X
    matrixDimension := n
    faithfulRepresentation := ρ
    faithfulRepresentationSmooth := hρ
    faithfulRepresentationInjective := hρi
    faithfulRepresentationDifferentialInjective := hρd
    normalization := normalization
    positiveCartan := positive
    positiveCartanInjective := hpositive
    positiveCartanExp := hexp }⟩

end SpecifiedBorel

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
set_option maxHeartbeats 3600000 in
/-- The positive direction of the geometric Borel may be chosen in
the prescribed Cartan, since that Cartan is the tangent image of
the prescribed split torus.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
def originalSimpleFactorBorelDirection
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    (T B : Subobject G) (θ : MulAut (RP G))
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    (hT : IsGeometricMaximalTorus ℝ ℂ G T)
    (hSplit : IsSplitTorus ℝ (T : Grp (Over S))) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (hTB : T ≤ B)
    (hθ : ∃ τ : G ⟶ G, τ ≫ τ = 𝟙 G ∧ (∀ x : RP G, θ x = x ≫ τ.hom.hom) ∧
      @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
        {z | z ≫ τ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hA : borelThetaIntersection θ (subgroupSchemePoints G B pt) = subgroupSchemePoints G T pt)
    (ha : let A := (T : Grp (Over S))
      let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
      let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
      let : Smooth A.X.hom := hSplit.smooth
      (homLieDifferential (I := Chart A) (J := Chart G)
        (realGroupHom T.arrow)).toLinearMap.range = a.toSubmodule) :
    {Y : a // OriginalSimpleFactorBorelDatum G T B θ a Y} := by
  classical
  apply Classical.choice
  obtain ⟨τ, hτ, hreal, hc⟩ := hθ
  obtain ⟨a₀, ha₀, Y, c, m, logA, hreg, hGeom⟩ :=
    exists_original_geometricBorelFactorization G T B hT hSplit hB hTB τ hτ θ hreal hc hA
  letI := ha₀
  let A := (T : Grp (Over S))
  let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
  let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : Smooth A.X.hom := hSplit.smooth
  obtain ⟨_, _, hBimage, hcY, _, _, _⟩ := hGeom.torusProjection
  let j := realGroupHom T.arrow
  let e := (lieAlgebraModelEquiv (I := Chart A) (G := RP A)).toLinearEquiv.trans c.symm
  have he (X : Tangent A) :
      (e X : Tangent G) = homLieDifferential (I := Chart A) (J := Chart G) j X :=
    hcY X
  have hTor : (homLieDifferential (I := Chart A) (J := Chart G) j).toLinearMap.range =
      a₀.toSubmodule := by
    ext X
    constructor
    · rintro ⟨Z, rfl⟩
      exact (he Z) ▸ (e Z).property
    · intro hX
      obtain ⟨Z, hZ⟩ := e.surjective ⟨X, hX⟩
      exact ⟨Z, (he Z).symm.trans (congrArg Subtype.val hZ)⟩
  have hCartan : a₀ = a := LieSubalgebra.toSubmodule_injective (hTor.symm.trans ha)
  subst a₀
  exact ⟨⟨Y, hT, hSplit, hB, hTB, hA, ⟨τ, hτ, hreal, hc⟩, hreg, ha, hBimage⟩⟩

end Langlands.RealCoveringGroups
