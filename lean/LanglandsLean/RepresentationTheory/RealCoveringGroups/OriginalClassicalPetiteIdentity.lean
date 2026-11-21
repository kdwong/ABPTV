import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalClassicalReferenceFamily
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactIdentityReference
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAlgebraicFiniteCommonCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAmbientCoveringMaps
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteFiniteCartanComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanCentralizerGeometry

/-! # Spherical petite types on the original compact identity subgroup -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule LieGroups RootPairing Topology
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

section ReferenceTransfer

variable {S G H ES E F V W rootIndex R X Y : Type*}
  [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [T2Space S]
  [ChartedSpace ES S] [LieGroup 𝓘(ℝ, ES) ∞ S]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [ChartedSpace F H] [LieGroup 𝓘(ℝ, F) ∞ H]
  [Fintype R] [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing R ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]

local notation "IS" => 𝓘(ℝ, ES)
local notation "IG" => 𝓘(ℝ, E)
local notation "IH" => 𝓘(ℝ, F)
local notation "IV" => 𝓘(ℝ, V)
local notation "IW" => 𝓘(ℝ, W)
set_option quotPrecheck false in
local notation "C[" K "]" => (Subgroup.connectedComponentOfOne ↥K).map (K).subtype
set_option quotPrecheck false in
local notation "N[" A "," K "]" => K ⊓ Subgroup.normalizer (A : Set _)
set_option quotPrecheck false in
local notation "Q[" A "," K "]" => ↥(N[A, K]) ⧸ (A).subgroupOf (N[A, K])
set_option quotPrecheck false in
local notation "d[" src "," dst "," f "]" => (homLieDifferential (I := src) (J := dst) f).toLinearMap

set_option maxHeartbeats 1500000 in
private def HasPrescribedSphericalPetiteClassification
    (A K : Subgroup H) [ChartedSpace W K] [LieGroup IW ∞ K] [CompactSpace K]
    (rootOf : rootIndex → R) (rotation : rootIndex → ℝ → K) (h₀ : ∀ i, rotation i 0 = 1) : Prop :=
  ∃ (Δ : P.Base) (w : Q[A, K] ≃* P.weylGroup) (v : rootIndex → ↥(N[A, K])),
    (∀ i, (v i).val = (rotation i (Real.pi / 2)).val) ∧
    (∀ i, w (QuotientGroup.mk (v i)) = weylGroup.ofIdx P (rootOf i)) ∧
    SphericalPetiteClassification (I := IW) P Δ A K
      (fun i ↦ rootCompactGenerator (I := IW) (rotation i) (h₀ i)) w

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
private theorem exists_prescribedSphericalPetiteClassification_of_finiteCartanComparison
    (A' L' : Subgroup H) [ChartedSpace W L'] [LieGroup IW ∞ L'] [CompactSpace L']
    (refRotation : rootIndex → ℝ → L')
    (hη : ∀ i, ContMDiff 𝓘(ℝ, ℝ) IW ∞ (refRotation i))
    (hη₀ : ∀ i, refRotation i 0 = 1) (hηm : ∀ i s t, refRotation i (s + t) = refRotation i s * refRotation i t)
    (rootOf : rootIndex → R)
    (hReference : HasPrescribedSphericalPetiteClassification (W := W) P A' L' rootOf refRotation hη₀)
    (f : S →* G) (g : S →* H) (hf : IsCoveringMap f) (hg : IsCoveringMap g)
    (hfs : Function.Surjective f) (hgs : Function.Surjective g) [Finite f.ker] [Finite g.ker]
    (hfC : f.ker ≤ Subgroup.center S) (hgC : g.ker ≤ Subgroup.center S)
    (hfd : IsLocalDiffeomorph IS IG ∞ f) (hgd : IsLocalDiffeomorph IS IH ∞ g)
    [CompleteSpace E] [CompleteSpace F] [CompleteSpace ES]
    (u : GroupLieAlgebra IG G ≃ₗ⁅ℝ⁆ GroupLieAlgebra IH H)
    (hu : ∀ X, d[IS, IH, g] X = u (d[IS, IG, f] X))
    (a : Submodule ℝ (GroupLieAlgebra IG G)) (a' : Submodule ℝ (GroupLieAlgebra IH H))
    (ha : ∀ X, X ∈ a ↔ u X ∈ a')
    (A : Subgroup G)
    (hA : A = Subgroup.centralizer (exponentialSubgroup (M := IG) a : Set G))
    (hA' : A' = Subgroup.centralizer (exponentialSubgroup (M := IH) a' : Set H))
    (K : Subgroup G) (K' : Subgroup H)
    [ChartedSpace V K] [LieGroup IV ∞ K] [CompactSpace K]
    [ChartedSpace W K'] [LieGroup IW ∞ K']
    (L : Subgroup G) (hL : C[K] = L) (hL' : C[K'] = L')
    [ChartedSpace V L] [LieGroup IV ∞ L] [CompactSpace L]
    (hK : ContMDiff IV IG ∞ K.subtype) (hK' : ContMDiff IW IH ∞ K'.subtype)
    (hKS : ContMDiff IV IG ∞ L.subtype) (hKS' : ContMDiff IW IH ∞ L'.subtype)
    (hi : Function.Injective (d[IW, IH, L'.subtype]))
    (hLie : ∀ X, X ∈ (d[IV, IG, K.subtype]).range ↔ u X ∈ (d[IW, IH, K'.subtype]).range)
    (rotation : rootIndex → ℝ → L)
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) IV ∞ (rotation i))
    (hγ₀ : ∀ i, rotation i 0 = 1)
    (hγm : ∀ i s t, rotation i (s + t) = rotation i s * rotation i t)
    (hZ : ∀ i, d[IW, IH, L'.subtype] (rootCompactGenerator (I := IW) (refRotation i) (hη₀ i)) =
      u (d[IV, IG, L.subtype] (rootCompactGenerator (I := IV) (rotation i) (hγ₀ i)))) :
    HasPrescribedSphericalPetiteClassification (W := V) P A L rootOf rotation hγ₀ := by
  obtain ⟨Δ, refWeyl, v', hv', hRefWeyl, hRefClassification⟩ := hReference
  obtain ⟨q, v, hv, hComp, hClassification⟩ :=
    exists_sphericalPetiteClassification_of_finiteCartanComparison
      P Δ f g hf hg hfs hgs hfC hgC hfd hgd u hu a a' ha A A' hA hA'
      K K' L L' hL hL' hK hK' hKS hKS' hi hLie rotation refRotation hγ hη hγ₀ hη₀ hγm hηm hZ v' hv'
  exact ⟨Δ, q.trans refWeyl, v, hv,
    fun i ↦ (congrArg refWeyl (hComp i)).trans (hRefWeyl i),
    (hClassification refWeyl).mpr hRefClassification⟩

end ReferenceTransfer

section PrescribedReferenceFamily

open Matrix

attribute [local instance] realVectorGroupChartedSpace realVectorGroupLieGroup

private instance prescribedReferenceFinite {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := inferInstanceAs (FiniteDimensional ℝ E)

local instance (priority := 2000) prescribedReferenceMatrixTopology
    {i : Type*} [Fintype i] [DecidableEq i] : TopologicalSpace (Matrix i i ℝ) :=
  let m : NormedAddCommGroup (Matrix i i ℝ) := inferInstance
  m.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

local instance prescribedReferenceMatrixComplete
    {i : Type*} [Fintype i] [DecidableEq i] : CompleteSpace (Matrix i i ℝ) :=
  FiniteDimensional.complete ℝ _

local notation "𝔰" => SpecialLinear.sl (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
private theorem exists_classical_reductive_reference_with_prescribed_weyl_data
    {G E V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    (θ : MulAut G) (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ.symm) (hinv : Function.Involutive θ)
    [ChartedSpace V (cartanFixedSubgroup θ)] [LieGroup 𝓘(ℝ, V) ∞ (cartanFixedSubgroup θ)]
    [CompactSpace (cartanFixedSubgroup θ)]
    {r : ℕ} (R : G →* (Matrix (Fin r) (Fin r) ℝ)ˣ)
    (hR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin r) (Fin r) ℝ) ∞ R)
    (hRi : Function.Injective R)
    (hRθ : ∀ x, (R (θ x) : Matrix (Fin r) (Fin r) ℝ) =
      (↑((R x)⁻¹) : Matrix (Fin r) (Fin r) ℝ)ᵀ)
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, E) G)]
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : GroupLieAlgebra 𝓘(ℝ, E) G) =
      -(X : GroupLieAlgebra 𝓘(ℝ, E) G))
    (hAb : ∀ X Y : a, ⁅(X : GroupLieAlgebra 𝓘(ℝ, E) G),
      (Y : GroupLieAlgebra 𝓘(ℝ, E) G)⁆ = 0)
    (φ : a.root → 𝔰 →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
    (hφ : ∀ α, IsNormalizedRootHom (IC := 𝓘(ℝ, V)) a (cartanFixedSubgroup θ).subtype
      θ hs hi α (φ α)) :
    let 𝔤 := GroupLieAlgebra 𝓘(ℝ, E) G
    let D := derivedSeries ℝ 𝔤 1
    let aD := a.comap D.incl
    let : IsKilling ℝ D := isKilling_derivedSeries
    let : aD.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries a
    let : IsTriangularizable ℝ aD D := Langlands.RootData.isTriangularizable_comap_ideal a D
    let P := IsKilling.rootSystem aD
    let n := Module.finrank ℝ (center ℝ 𝔤)
    let Z := Multiplicative (Fin n → ℝ)
    HasClassicalSimpleCartanTypes aD →
    ∃ T : SemisimplePetiteReference,
      let H := Z × T.G
      let M := 𝓘(ℝ, (Fin n → ℝ) × T.E)
      let J := 𝓘(ℝ, T.V)
      let : ChartedSpace ((Fin n → ℝ) × T.E) H :=
        inferInstanceAs (ChartedSpace (ModelProd (Fin n → ℝ) T.E) H)
      let : LieGroup M ∞ H :=
        (show M = (𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, T.E) from modelWithCornersSelf_prod).symm ▸
          inferInstanceAs (LieGroup ((𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, T.E)) ∞ H)
      let 𝔥 := GroupLieAlgebra M H
      let τ := (splitCenterInvolution (Fin n → ℝ)).prodCongr T.θ
      let A' := T.A.comap (MonoidHom.snd Z T.G)
      let K' := (⊥ : Subgroup Z).prod T.K
      ∃ (L : 𝔤 ≃ₗ⁅ℝ⁆ 𝔥) (b : LieSubalgebra ℝ 𝔥)
        (hτ : ContMDiff M M ∞ τ) (hτi : ContMDiff M M ∞ τ.symm),
        HasCentralRadical ℝ 𝔥 ∧ b.IsCartanSubalgebra ∧
        (∀ X : b, mulAutDifferential τ hτ hτi (X : 𝔥) = -(X : 𝔥)) ∧
        (∀ X, X ∈ a ↔ L X ∈ b) ∧
        (∀ X, L (mulAutDifferential θ hs hi X) = mulAutDifferential τ hτ hτi (L X)) ∧
        cartanFixedSubgroup τ = K' ∧
        A' = Subgroup.centralizer (exponentialSubgroup (M := M) b.toSubmodule : Set H) ∧
        ∃ (m : ℕ) (Q : H →* (Matrix (Fin m) (Fin m) ℝ)ˣ),
          ContMDiff M 𝓘(ℝ, Matrix (Fin m) (Fin m) ℝ) ∞ Q ∧ Function.Injective Q ∧
          (∀ x, (Q (τ x) : Matrix (Fin m) (Fin m) ℝ) = (↑((Q x)⁻¹) : Matrix (Fin m) (Fin m) ℝ)ᵀ) ∧
          ∃ (s : ChartedSpace T.V K'),
            letI := s
            ∃ (hKL : LieGroup J ∞ K') (hKc : CompactSpace K') (hKn : ConnectedSpace K'),
              letI := hKL
              letI := hKc
              letI := hKn
              ContMDiff J M ∞ K'.subtype ∧
              ∃ (q : a.root ≃ aD.root) (refRotation : a.root → ℝ → K') (hη₀ : ∀ α, refRotation α 0 = 1),
                (∀ α (X : aD), (q α).1 X = α.1 ⟨X.val.val, X.property⟩) ∧
                (∀ α, ContMDiff 𝓘(ℝ, ℝ) J ∞ (refRotation α)) ∧ (∀ α s t, refRotation α (s + t) = refRotation α s * refRotation α t) ∧
                (∀ α, mfderiv 𝓘(ℝ, ℝ) M (fun t ↦ K'.subtype (refRotation α t)) 0 (1 : ℝ) =
                  L (normalizedRootGenerator (φ α))) ∧
                HasPrescribedSphericalPetiteClassification (W := T.V)
                  P A' K' q.toFun refRotation hη₀ := by
  exact exists_classical_reductive_reference_of_prescribed_roots
    (V := V) θ hs hi hinv R hR hRi hRθ a ha hAb φ hφ

end PrescribedReferenceFamily

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth originalRealLieSimplicityCharts
  originalRealLieSimplicityLieGroup originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure LieRing.ofAssociativeRing openSubgroupChartedSpace
  openSubgroupLieGroup realVectorGroupChartedSpace realVectorGroupLieGroup

local notation "R" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Iₐ" G:arg => 𝓘(ℝ, E G)
local notation "Lie[" G "]" => GroupLieAlgebra (Iₐ G) (Sℝ ⟶ Grp.X G)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom]

private instance classicalIdentityTopologicalGroup : IsTopologicalGroup (Sℝ ⟶ G.X) :=
  topologicalGroup_of_lieGroup (Iₐ G) ∞
private instance classicalIdentityFinite : FiniteDimensional ℝ Lie[G] :=
  inferInstanceAs (FiniteDimensional ℝ (E G))

/-- Classical type for a splitting Cartan of a reductive Lie algebra
means classical type on each of its derived simple ideals.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
def HasClassicalDerivedCartanTypes
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [HasCentralRadical ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L] : Prop :=
  let D := derivedSeries ℝ L 1
  let aD := a.comap D.incl
  letI : IsKilling ℝ D := isKilling_derivedSeries
  letI : aD.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries a
  letI : IsTriangularizable ℝ aD D := Langlands.RootData.isTriangularizable_comap_ideal a D
  HasClassicalSimpleCartanTypes aD

private theorem compactIdentityImage_eq_of_connected {L : Type*}
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L] (K : Subgroup L) [ConnectedSpace K] :
    (Subgroup.connectedComponentOfOne K).map K.subtype = K := by
  ext x
  constructor
  · rintro ⟨y, _, rfl⟩
    exact y.property
  · intro hx
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    change (⟨x, hx⟩ : K) ∈ connectedComponent (1 : K)
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial

private theorem compactDifferentialRange_of_fixed_eq {H F W : Type*}
    [Group H] [TopologicalSpace H] [T2Space H] [IsTopologicalGroup H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F H] [LieGroup 𝓘(ℝ, F) ∞ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (τ : MulAut H) (hs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ τ)
    (hi : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ τ.symm)
    (K : Subgroup H) (he : cartanFixedSubgroup τ = K)
    [ChartedSpace W K] [LieGroup 𝓘(ℝ, W) ∞ K]
    (hK : ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, F) ∞ K.subtype) :
    (homLieDifferential (I := 𝓘(ℝ, W)) (J := 𝓘(ℝ, F)) K.subtype).toLinearMap.range =
      (fixedLieSubalgebra (mulAutDifferential τ hs hi)).toSubmodule := by
  subst K
  exact range_mfderiv_cartanFixedSubgroup τ hs hi hK

set_option quotPrecheck false in
local notation "N[" A "," K "]" => (K ⊓ Subgroup.normalizer (A : Set _) : Subgroup _)
set_option quotPrecheck false in
local notation "W[" A "," K "]" => ↥(N[A, K]) ⧸ (A).subgroupOf (N[A, K])

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 14000000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The original compact identity subgroup has the spherical petite
classification for its prescribed normalized family, with precisely
its own quarter-turn classes representing the original reflections.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_originalClassicalIdentity_sphericalPetite
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (Sℝ ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (Iₐ G) (Iₐ G) ∞ θ) (hi : ContMDiff (Iₐ G) (Iₐ G) ∞ θ.symm)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (cartanFixedSubgroup θ)] [LieGroup 𝓘(ℝ, V) ∞ (cartanFixedSubgroup θ)]
    [CompactSpace (cartanFixedSubgroup θ)]
    (hK : ContMDiff 𝓘(ℝ, V) (Iₐ G) ∞ (cartanFixedSubgroup θ).subtype)
    (P : Subobject G) (hP : IsGeometricMaximalTorus ℝ ℂ G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
    [HasCentralRadical ℝ Lie[G]] :
    let T := (P : Grp (Over (Spec R)))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    let t : (Sℝ ⟶ T.X) →* (Sℝ ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op Sℝ)).hom
    let K := cartanFixedSubgroup θ
    let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, V) ∞
    let C := Subgroup.connectedComponentOfOne (Sℝ ⟶ G.X)
    let K₀ := Subgroup.connectedComponentOfOne K
    let B := (subgroupSchemePoints G P Sℝ).comap C.subtype
    let D := derivedSeries ℝ Lie[G] 1
    let : IsKilling ℝ D := isKilling_derivedSeries
    ∀ (a : LieSubalgebra ℝ Lie[G]) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Lie[G]],
      (homLieDifferential (I := Iₐ T) (J := Iₐ G) t).toLinearMap.range = a.toSubmodule →
      (∀ X : a, mulAutDifferential θ hs hi (X : Lie[G]) = -(X : Lie[G])) →
      (∀ X Y : a, ⁅(X : Lie[G]), (Y : Lie[G])⁆ = 0) →
      HasClassicalDerivedCartanTypes a →
      ∀ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Lie[G]),
        (∀ α, IsNormalizedRootHom (IG := Iₐ G) (IC := 𝓘(ℝ, V)) a K.subtype θ hs hi α (φ α)) →
        ∀ (rot : a.root → ℝ → K),
          (∀ α, IsNormalizedRootRotation (IG := Iₐ G) (IK := 𝓘(ℝ, V)) K.subtype (φ α) (rot α)) →
          let aD := a.comap D.incl
          let : aD.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries a
          let : IsTriangularizable ℝ aD D := Langlands.RootData.isTriangularizable_comap_ideal a D
          let Q := IsKilling.rootSystem aD
          ∃ (q : a.root ≃ aD.root) (j : K₀ →* C),
            (∀ α (X : aD), (q α).1 X = α.1 ⟨X.val.val, X.property⟩) ∧
            (∀ k, (j k).val = k.val.val) ∧
            let L := j.range
            ∃ (s : ChartedSpace V L),
              letI := s
              ∃ (hLie : LieGroup 𝓘(ℝ, V) ∞ L) (hLc : CompactSpace L),
                letI := hLie
                letI := hLc
                let N := N[B, L]
                let : (B.subgroupOf N).Normal := normal_subgroupOf_inf_normalizer B L
                ∃ (curve : a.root → ℝ → L) (hγ₀ : ∀ α, curve α 0 = 1)
                  (Δ : Q.Base) (w : (↥N ⧸ B.subgroupOf N) ≃* Q.weylGroup) (v : a.root → N),
                  (∀ α t, (curve α t).val.val = (rot α t).val) ∧
                  (∀ α, (v α).val.val = (rot α (Real.pi / 2)).val) ∧
                  (∀ α, w (QuotientGroup.mk (v α)) = weylGroup.ofIdx Q (q α)) ∧
                  let Z : a.root → GroupLieAlgebra 𝓘(ℝ, V) L :=
                    fun α ↦ rootCompactGenerator (I := 𝓘(ℝ, V)) (curve α) (hγ₀ α)
                  SphericalPetiteClassification (I := 𝓘(ℝ, V)) Q Δ B L Z w := by
  classical
  have realization := exists_original_algebraic_cartan_realization G ϑ hϑ θ hθ hc
  have faithful := realization.2.2
  clear realization
  obtain ⟨r, R₀, hR₀, hR₀i, hR₀θ⟩ := faithful
  intro T _ _ _ t K _ C K₀ B D _ a _ _ ht ha hAb hClassical φ hφ rot hr aD _ _ Q
  let I := Iₐ G
  let J := 𝓘(ℝ, V)
  let Gᵣ := (Sℝ ⟶ G.X)
  letI : CompleteSpace (E G) := FiniteDimensional.complete ℝ _
  letI : LocallyConnectedSpace Gᵣ := ChartedSpace.locallyConnectedSpace (E G) Gᵣ
  letI : Fact (IsOpen (C : Set Gᵣ)) := ⟨isOpen_connectedComponent⟩
  have compactInclusion := exists_compactIdentity_range_in_ambientIdentity
    (G := Gᵣ) («E» := E G) (V := V) («ι» := a.root) K hK rot
  have compactIdentity := compactInclusion
    (fun α ↦ (hr α).1) (fun α ↦ (hr α).2.1) (fun α ↦ (hr α).2.2.1)
  obtain ⟨j, hj, s, hLie, hLc, hLn, hLs, hLrange, curve, hγ₀, hγs, hγm, hγ, hγd⟩ :=
    compactIdentity
  let L := j.range
  letI : ChartedSpace V L := s
  letI : LieGroup J ∞ L := hLie
  letI : CompactSpace L := hLc
  letI : ConnectedSpace L := hLn
  have hinv : Function.Involutive θ := by
    intro x
    rw [hθ, hθ, Category.assoc, ← Grp.comp_hom_hom, hϑ, Grp.id_hom_hom, Category.comp_id]
  have reference := exists_classical_reductive_reference_with_prescribed_weyl_data
    («E» := E G) (V := V) θ hs hi hinv R₀ hR₀ hR₀i hR₀θ
  have prescribed := reference a ha hAb φ hφ
  have family := prescribed hClassical
  obtain ⟨U, comparison⟩ := family
  obtain ⟨u, b, hτ, hτi, hRad', hbCartan, hb, hab, hθτ, hK', hA', m, R₁, hR₁, hR₁i,
    hR₁τ, s', hLie', hK'c, hK'n, hK's, q, refCurve, hη₀, hq, hηs, hηm, hηd, refClassification⟩ :=
    comparison
  let n := Module.finrank ℝ (center ℝ Lie[G])
  let Z := Multiplicative (Fin n → ℝ)
  let H := Z × U.G
  let F := (Fin n → ℝ) × U.E
  letI : NormedAddCommGroup F := inferInstanceAs (NormedAddCommGroup ((Fin n → ℝ) × U.E))
  letI : NormedSpace ℝ F := inferInstanceAs (NormedSpace ℝ ((Fin n → ℝ) × U.E))
  letI : FiniteDimensional ℝ F := inferInstanceAs (FiniteDimensional ℝ ((Fin n → ℝ) × U.E))
  let I' := 𝓘(ℝ, F)
  let J' := 𝓘(ℝ, U.V)
  letI : ChartedSpace F H := inferInstanceAs (ChartedSpace (ModelProd (Fin n → ℝ) U.E) H)
  letI : LieGroup I' ∞ H :=
    (show I' = (𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, U.E) from modelWithCornersSelf_prod).symm ▸
      inferInstanceAs (LieGroup ((𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, U.E)) ∞ H)
  letI : IsTopologicalGroup H := topologicalGroup_of_lieGroup I' ∞
  letI : CompleteSpace F := FiniteDimensional.complete ℝ _
  letI : T2Space Z := inferInstanceAs (T2Space (Fin n → ℝ))
  letI : T2Space H := inferInstanceAs (T2Space (Z × U.G))
  letI : ConnectedSpace Z := inferInstanceAs (ConnectedSpace (Fin n → ℝ))
  letI : ConnectedSpace H := inferInstanceAs (ConnectedSpace (Z × U.G))
  letI : LocallyConnectedSpace H := ChartedSpace.locallyConnectedSpace F H
  letI : Fact (IsOpen (Subgroup.connectedComponentOfOne H : Set H)) := ⟨isOpen_connectedComponent⟩
  let τ := (splitCenterInvolution (Fin n → ℝ)).prodCongr U.θ
  let A' := U.A.comap (MonoidHom.snd Z U.G)
  let K' := (⊥ : Subgroup Z).prod U.K
  letI : ChartedSpace U.V K' := s'
  letI : LieGroup J' ∞ K' := hLie'
  letI : CompactSpace K' := hK'c
  letI : ConnectedSpace K' := hK'n
  letI := hRad'
  letI := hbCartan
  have commonCover := exists_original_cartan_identityComponents_finite_common_cover
    («E» := E G) (F := F) r m θ τ hs hτ R₀ R₁ hR₀ hR₁ hR₀i hR₁i hR₀θ hR₁τ a b ha hb u
  obtain ⟨rC, rH, hrC, hrH, Graph, hpL, hqL, hpS, hqS, hpC, hqC, hpZ, hqZ,
    hpFin, hqFin, _, hGraph⟩ := commonCover
  let e := rC.trans u
  have hZ (α : a.root) :
      homLieDifferential (I := J') (J := I') K'.subtype (rootCompactGenerator (refCurve α) (hη₀ α)) =
        e (homLieDifferential (I := J) (J := I) L.subtype (rootCompactGenerator (curve α) (hγ₀ α))) := by
    have hReferenceGenerator :=
      rootCompactGenerator_comp_monoidHom (I := J') (J := I')
        K'.subtype hK's (refCurve α) (hηs α) (hη₀ α)
    change mfderiv 𝓘(ℝ, ℝ) I' (K'.subtype ∘ refCurve α) 0 (1 : ℝ) = _ at hReferenceGenerator
    have hOriginalGenerator := (hγd α).trans (hr α).2.2.2
    have hOriginal := hOriginalGenerator.symm.trans (hrC _).symm
    exact (hReferenceGenerator.symm.trans (hηd α)).trans
      (congrArg (fun Y : Lie[G] ↦ u Y) hOriginal)
  let H₀ := Subgroup.connectedComponentOfOne H
  let ZG := lieSubalgebraModelSubmodule (lieHomomorphismGraph (rC.trans (u.trans rH.symm)).toLieHom)
  let IG := 𝓘(ℝ, ZG)
  letI : CompleteSpace ZG := FiniteDimensional.complete ℝ _
  letI : IsTopologicalGroup Graph.Carrier := topologicalGroup_of_lieGroup IG ∞
  letI : ChartedSpace ZG Graph.Carrier := Graph.chartedSpace
  letI : LieGroup IG ∞ Graph.Carrier := Graph.lieGroup
  have transfer := exists_prescribedSphericalPetiteClassification_of_finiteCartanComparison
    (S := Graph.Carrier) (G := ↥C) (H := H) (rootIndex := a.root)
    (ES := ↥ZG) («E» := E G) (F := F) (V := V) (W := U.V) Q
    A' K' refCurve hηs hη₀ hηm q.toFun refClassification
  let p := Graph.sourceHom
  let g := H₀.subtype.comp Graph.targetHom
  have ambientCover := identityComponent_covering_ambient_properties (EE := ZG) (EG := F)
    Graph.targetHom hqC hqS hqL hqFin
  obtain ⟨hgC, hgL, _, hgker, hgFin, hgRange, _, hgd⟩ := ambientCover
  have hgS : Function.Surjective g := by
    intro x
    apply show ∀ y ∈ g.range, ∃ z, g z = y from fun _ h ↦ h
    rw [hgRange]
    change x ∈ connectedComponent (1 : H)
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  letI : Finite p.ker := hpFin
  letI : Finite g.ker := hgFin
  have hgZ : g.ker ≤ Subgroup.center Graph.Carrier := hgker.le.trans hqZ
  have transferCovers := @transfer p g hpC hgC hpS hgS hpFin hgFin hpZ hgZ hpL hgL
    (inferInstanceAs (CompleteSpace (E G))) (inferInstanceAs (CompleteSpace F))
    (inferInstanceAs (CompleteSpace ZG))
  have projectedChainRule := DFunLike.congr_fun hgd
  have he := fun X ↦ (projectedChainRule X).trans ((hrH _).symm.trans (hGraph X))
  have transferLie := transferCovers e he
  let a₀ := a.toSubmodule.comap rC.toLinearMap
  have ha₀ (X : GroupLieAlgebra I C) : X ∈ a₀ ↔ e X ∈ b.toSubmodule := hab (rC X)
  let OC : TopologicalSpace.Opens Gᵣ := ⟨(C : Set Gᵣ), isOpen_connectedComponent⟩
  have hC : IsLocalDiffeomorph I I ∞ (C.subtype : C → Gᵣ) :=
    TauCeti.isLocalDiffeomorph_subtype_val (U := OC)
  letI : Finite C.subtype.ker := by rw [Subgroup.ker_subtype]; infer_instance
  have hAmap : a₀.map (homLieHom C.subtype hC.contMDiff).toLinearMap = a.toSubmodule := by
    ext X
    constructor
    · rintro ⟨Y, hY, rfl⟩
      change homLieDifferential (I := I) (J := I) C.subtype Y ∈ a
      rw [← hrC]
      exact hY
    · intro hX
      obtain ⟨Y, rfl⟩ := rC.surjective X
      exact ⟨Y, hX, (hrC Y).symm⟩
  have centralizerComparison :=
    centralizer_exponentialSubgroup_eq_comap_original_splitTorus (G := G) P hP.1 hT
      («E» := E G) (H := ↥C) C.subtype hC.contMDiff a₀
  have hB : B = Subgroup.centralizer (exponentialSubgroup (M := I) a₀ : Set C) :=
    (centralizerComparison a ht hAmap).symm
  have transferCartan := transferLie a₀ b.toSubmodule ha₀ B hB hA'
  have hLId := compactIdentityImage_eq_of_connected L
  have hKId := compactIdentityImage_eq_of_connected K'
  have transferGroups := transferCartan L K' L hLId hKId
  letI : Finite K'.subtype.ker := by rw [Subgroup.ker_subtype]; infer_instance
  have hK'i : Function.Injective (homLieDifferential (I := J') (J := I') K'.subtype).toLinearMap :=
    injective_mfderiv_of_finite_ker K'.subtype hK's
  have hKr := range_mfderiv_cartanFixedSubgroup θ hs hi hK
  have hK'r := compactDifferentialRange_of_fixed_eq τ hτ hτi K' hK' hK's
  have hRanges (X : GroupLieAlgebra I C) :
      X ∈ (homLieDifferential (I := J) (J := I) L.subtype).toLinearMap.range ↔
      e X ∈ (homLieDifferential (I := J') (J := I') K'.subtype).toLinearMap.range := by
    have hLeft := hLrange X
    rw [← hrC X] at hLeft
    change _ ↔ rC X ∈ LinearMap.range (mfderiv J I K.subtype (1 : K)).toLinearMap at hLeft
    rw [hKr] at hLeft
    have hTheta := mem_fixedLieSubalgebra (mulAutDifferential θ hs hi) (rC X)
    have hTau := mem_fixedLieSubalgebra (mulAutDifferential τ hτ hτi) (u (rC X))
    have hCompatibility := hθτ (rC X)
    have hFixed :
        mulAutDifferential θ hs hi (rC X) = rC X ↔
          mulAutDifferential τ hτ hτi (u (rC X)) = u (rC X) :=
      ⟨fun h ↦ hCompatibility.symm.trans (congrArg (fun Y : Lie[G] ↦ u Y) h),
        fun h ↦ u.injective (hCompatibility.trans h)⟩
    have hRight :=
      (congrArg (fun S : Submodule ℝ (GroupLieAlgebra I' H) ↦ e X ∈ S) hK'r).to_iff
    exact hLeft.trans ((hTheta.trans (hFixed.trans hTau.symm)).trans hRight.symm)
  set_option backward.isDefEq.respectTransparency true in
  have transferCompact := transferGroups hLs hK's hLs hK's hK'i hRanges
  set_option backward.isDefEq.respectTransparency true in
  have transported := transferCompact curve hγs hγ₀ hγm hZ
  obtain ⟨Δ, w, v, hv, hreflect, hclass⟩ := transported
  refine ⟨q, j, hq, hj, s, hLie, hLc, curve, hγ₀, Δ, w, v, hγ, ?_, hreflect, hclass⟩
  intro α
  exact (congrArg Subtype.val (hv α)).trans (hγ α (Real.pi / 2))

end Langlands.RealCoveringGroups
