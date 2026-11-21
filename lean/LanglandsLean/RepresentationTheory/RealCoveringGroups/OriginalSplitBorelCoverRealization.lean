import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleFactorBorelNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedFamilyOnSplitCartan

/-! # The normalized roots of a prescribed connected split cover -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieGroups LieModule RealCoveringGroup
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.RootData Langlands.Tori
open scoped CategoryTheory.MonObj Classical ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
local notation "RP" G:arg => (pt ⟶ Grp.X G)
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (RP G)
local notation "SL" => RealSL 2
local notation "IS" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local notation "sl" => SpecialLinear.sl (Fin 2) ℝ

attribute [local instance] originalComponentIsogenyOver originalComponentIsogenyGrp
  originalComponentIsogenyTopology originalComponentIsogenySmooth originalComponentIsogenyConnected
  originalComponentIsogenyAlgebraicGroup originalComponentIsogenyCharts originalComponentIsogenyLieGroup
  originalComponentIsogenyT2 originalComponentIsogenyRegularity originalComponentIsogenyTopologicalGroup
  leviFactorTangentFiniteDimensional splitCartanFamilyAlgClosure
attribute [local instance 100] LieRing.ofAssociativeRing

section Cover

variable (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom] [IsKilling ℝ (Tangent G)]
  (T B : Subobject G) (θ : MulAut (RP G))
  (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
  {X : Type} [Group X] [TopologicalSpace X]
  (C : AlgebraicDoubleCover (RP G) X)

set_option quotPrecheck false in
local notation "Q" => subgroupSchemePoints G B pt
set_option quotPrecheck false in
local notation "A" => borelThetaIntersection θ Q
set_option quotPrecheck false in
local notation "K" => cartanFixedSubgroup θ
set_option quotPrecheck false in
local notation "Kt" => C.preimage K

/-- The normalized rank-one homomorphisms in the prescribed cover,
with the algebraic characters and coroots attached to that same
family.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
structure OriginalSplitBorelCoverRealization where
  torusDimension : ℕ
  compactDimension : ℕ
  torusChart : ChartedSpace (Fin torusDimension → ℝ) A
  compactChart : ChartedSpace (Fin compactDimension → ℝ) Kt
  torusGroup : letI := torusChart
    LieGroup 𝓘(ℝ, Fin torusDimension → ℝ) ∞ A
  compactGroup : letI := compactChart
    LieGroup 𝓘(ℝ, Fin compactDimension → ℝ) ∞ Kt
  compact : CompactSpace Kt
  connected : ConnectedSpace Kt
  projectionSmooth : letI := compactChart
    ContMDiff 𝓘(ℝ, Fin compactDimension → ℝ) (Chart G) ∞ (C.proj.comp (Kt).subtype)
  involutionSmooth : ContMDiff (Chart G) (Chart G) ∞ θ
  inverseInvolutionSmooth : ContMDiff (Chart G) (Chart G) ∞ θ.symm
  cartanInvolution : IsCartanInvolution (mulAutDifferential θ involutionSmooth inverseInvolutionSmooth)
  negatesCartan : ∀ x : a, mulAutDifferential θ involutionSmooth inverseInvolutionSmooth
    (x : Tangent G) = -(x : Tangent G)
  rootLieHom : a.root → sl →ₗ⁅ℝ⁆ Tangent G
  rotation : a.root → ℝ → Kt
  rootFamily :
    letI := torusChart
    letI := compactChart
    letI := torusGroup
    letI := compactGroup
    IsNormalizedRootFamily (IG := Chart G) (IK := 𝓘(ℝ, Fin compactDimension → ℝ))
      (IA := 𝓘(ℝ, Fin torusDimension → ℝ)) C Q K (compactCartanIntersection θ Q)
      θ involutionSmooth inverseInvolutionSmooth a rootLieHom rotation
  rootHom : a.root → SL →* RP G
  rootHomSmooth : ∀ α, ContMDiff IS (Chart G) ∞ (rootHom α)
  rootHomDifferential : ∀ α (X : GroupLieAlgebra IS SL),
    homLieDifferential (I := IS) (J := Chart G) (rootHom α) X =
      rootLieHom α (sl2TangentLieEquiv X)
  maximalTorus : IsGeometricMaximalTorus ℝ ℂ G T
  splitTorus : IsSplitTorus ℝ (T : Grp (Over S))
  algebraicRoots :
    let Tor := (T : Grp (Over S))
    let : IsClosedImmersion T.arrow.hom.hom.left := maximalTorus.1
    let : IsAffine Tor.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : Smooth Tor.X.hom := splitTorus.smooth
    ∃ (e : Tangent Tor ≃ₗ[ℝ] a) (χ : a.root → CharacterGroup R Tor)
      (c : a.root → CocharacterGroup R Tor),
      (∀ v, (e v : Tangent G) = homLieDifferential (I := Chart Tor) (J := Chart G)
        (realGroupHom T.arrow) v) ∧
      (letI : T.arrow.hom.hom.left.IsOver S := ⟨Over.w T.arrow.hom.hom⟩
        ∀ α, IsAlgebraicAdjointWeight G.X.left Tor.X.left T.arrow.hom.hom.left (χ α) (rootLieHom α sl2E)) ∧
      (∀ α v, characterTangentFunctional Tor (χ α) v = α.val (e v)) ∧
      (∀ α, e (mfderiv 𝓘(ℝ, ℝ) (Chart Tor) (cocharacterRealMap (c α))
        (1 : ℝˣ) (1 : ℝ)) = IsKilling.coroot α.val)

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
set_option maxHeartbeats 4800000 in
/-- Construct the normalized root family for the original compact
subgroup of the prescribed connected double cover. The original
split-torus differential identifies its Cartan with the specified one.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
def originalSplitBorelCoverRealization
    [IsTopologicalGroup X] [T2Space X] [ConnectedSpace X]
    (hC : IsTopologicalDoubleCover C) (Y : a)
    (datum : OriginalSimpleFactorBorelDatum G T B θ a Y) :
    OriginalSplitBorelCoverRealization G T B θ a C := by
  classical
  apply Classical.choice
  obtain ⟨ϑ, hϑ, hreal, hc⟩ := datum.compactRealForm
  let Tor := (T : Grp (Over S))
  let : IsClosedImmersion T.arrow.hom.hom.left := datum.maximalTorus.1
  let : IsAffine Tor.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : Smooth Tor.X.hom := datum.splitTorus.smooth
  let : T.arrow.hom.hom.left.IsOver S := ⟨Over.w T.arrow.hom.hom⟩
  let : GeometricallyConnected (G.X.left ↘ S) := inferInstanceAs (GeometricallyConnected G.X.hom)
  obtain ⟨nA, nK, cA, cK, lA, lK, hcompact, hconnected, hproj,
    a₀, ha₀, hs, hi, hcartan, hneg, φ, rot, f, coroot, hR, hf, hdf,
    _, _, _, e, χ, he, hχ, _, hdχ, hdc⟩ :=
    exists_normalized_family_on_splitCartan G T datum.maximalTorus datum.splitTorus
      ϑ hϑ θ hreal Q datum.cartanIntersection hc C hC
  letI := cA
  letI := cK
  letI := lA
  letI := lK
  letI := ha₀
  have hRange : (homLieDifferential (I := Chart Tor) (J := Chart G)
      (realGroupHom T.arrow)).toLinearMap.range = a₀.toSubmodule := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact (he v) ▸ (e v).property
    · intro hx
      obtain ⟨v, hv⟩ := e.surjective ⟨x, hx⟩
      exact ⟨v, (he v).symm.trans (congrArg Subtype.val hv)⟩
  have heq : a₀ = a := LieSubalgebra.toSubmodule_injective (hRange.symm.trans datum.torusImage)
  subst a₀
  exact ⟨{
    torusDimension := nA
    compactDimension := nK
    torusChart := cA
    compactChart := cK
    torusGroup := lA
    compactGroup := lK
    compact := hcompact
    connected := hconnected
    projectionSmooth := hproj
    involutionSmooth := hs
    inverseInvolutionSmooth := hi
    cartanInvolution := hcartan
    negatesCartan := hneg
    rootLieHom := φ
    rotation := rot
    rootFamily := hR
    rootHom := f
    rootHomSmooth := hf
    rootHomDifferential := hdf
    maximalTorus := datum.maximalTorus
    splitTorus := datum.splitTorus
    algebraicRoots := ⟨e, χ, coroot, he, hχ, hdχ, hdc⟩ }⟩

end Cover

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- The algebraic characters of the prescribed split torus apply
to any upper vectors in the same specified root lines.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem originalSplitBorel_algebraicRoots_of_upperWeights
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom] [IsKilling ℝ (Tangent G)]
    (T B : Subobject G) (θ : MulAut (RP G))
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)]
    {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X] [ConnectedSpace X]
    (C : AlgebraicDoubleCover (RP G) X) (hC : IsTopologicalDoubleCover C)
    (Y : a) (datum : OriginalSimpleFactorBorelDatum G T B θ a Y)
    (Z : a.root → Tangent G)
    (hZ : ∀ α, Z α ∈ rootSpace a α.val) :
    let Tor := (T : Grp (Over S))
    let : IsClosedImmersion T.arrow.hom.hom.left := datum.maximalTorus.1
    let : IsAffine Tor.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : Smooth Tor.X.hom := datum.splitTorus.smooth
    ∃ (e : Tangent Tor ≃ₗ[ℝ] a) (χ : a.root → CharacterGroup R Tor)
      (c : a.root → CocharacterGroup R Tor),
      (∀ v, (e v : Tangent G) = homLieDifferential (I := Chart Tor) (J := Chart G)
        (realGroupHom T.arrow) v) ∧
      (letI : T.arrow.hom.hom.left.IsOver S := ⟨Over.w T.arrow.hom.hom⟩
        ∀ α, IsAlgebraicAdjointWeight G.X.left Tor.X.left T.arrow.hom.hom.left (χ α) (Z α)) ∧
      (∀ α v, characterTangentFunctional Tor (χ α) v = α.val (e v)) ∧
      (∀ α, e (mfderiv 𝓘(ℝ, ℝ) (Chart Tor) (cocharacterRealMap (c α))
        (1 : ℝˣ) (1 : ℝ)) = IsKilling.coroot α.val) := by
  classical
  let Tor := (T : Grp (Over S))
  let : IsClosedImmersion T.arrow.hom.hom.left := datum.maximalTorus.1
  let : IsAffine Tor.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : Smooth Tor.X.hom := datum.splitTorus.smooth
  let cover := originalSplitBorelCoverRealization G T B θ a C hC Y datum
  obtain ⟨e, χ, c, he, hχ, hdχ, hdc⟩ := cover.algebraicRoots
  refine ⟨e, χ, c, he, ?_, hdχ, hdc⟩
  let j := T.arrow.hom.hom.left
  letI : j.IsOver S := ⟨Over.w T.arrow.hom.hom⟩
  letI : IsMonHom (j.asOver S) := inferInstanceAs (IsMonHom T.arrow.hom.hom)
  letI : Smooth (G.X.left ↘ S) := inferInstanceAs (Smooth G.X.hom)
  letI : Smooth (Tor.X.left ↘ S) := datum.splitTorus.smooth
  intro α
  let u := cover.rootLieHom α sl2E
  have hn := (cover.rootFamily.2.2.2.2.2 α).1.2.1
  have hu : u ∈ rootSpace a α.val :=
    weightSpace_le_genWeightSpace (Tangent G) _ (cover.rootFamily.2.2.2.2.2 α).1.2.2.2.1
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' («K» := ℝ)
    (⟨u, hu⟩ : rootSpace a α.val) (by simpa [u] using (sl2Hom_imageTriple _ hn).e_ne_zero)).mp
    (IsKilling.finrank_rootSpace_eq_one α.val (LieSubalgebra.isNonZero_coe_root α))
    ⟨Z α, hZ α⟩
  have hz : t • u = Z α := congrArg Subtype.val ht
  apply (lieAdjoint_weight_iff_dualNumber_conjugation G.X.left Tor.X.left j datum.splitTorus
    (χ α) (Z α)).mp
  intro x
  have h := (lieAdjoint_weight_iff_dualNumber_conjugation G.X.left Tor.X.left j datum.splitTorus
    (χ α) u).mpr (hχ α) x
  rw [← hz, map_smul, h, smul_comm]

end Langlands.RealCoveringGroups
