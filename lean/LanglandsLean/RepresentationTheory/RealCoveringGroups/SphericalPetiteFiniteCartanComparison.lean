import LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonCoverCartanCompactIdentity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteCommonCoverCurves

/-! # Spherical petite classification under a finite Cartan comparison -/

noncomputable section

open LieGroups
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

private instance finiteCartanComparisonRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {S G H ES E F V W ι R X Y : Type*}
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
  (P : RootPairing R ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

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

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
/-- A finite common covering matching the ambient Cartans, compact
Lie subspaces, and prescribed tangents transfers the two spherical
petite assertions on the actual compact identity subgroups.

Blueprint: unitary_shimura.common_cover_cartan_compact_identity
-/
theorem exists_sphericalPetiteClassification_of_finiteCartanComparison
    (f : S →* G) (g : S →* H) (hf : IsCoveringMap f) (hg : IsCoveringMap g)
    (hfs : Function.Surjective f) (hgs : Function.Surjective g) [Finite f.ker] [Finite g.ker]
    (hfC : f.ker ≤ Subgroup.center S) (hgC : g.ker ≤ Subgroup.center S)
    (hfd : IsLocalDiffeomorph IS IG ∞ f) (hgd : IsLocalDiffeomorph IS IH ∞ g)
    [CompleteSpace E] [CompleteSpace F] [CompleteSpace ES]
    (u : GroupLieAlgebra IG G ≃ₗ⁅ℝ⁆ GroupLieAlgebra IH H)
    (hu : ∀ X, d[IS, IH, g] X = u (d[IS, IG, f] X))
    (a : Submodule ℝ (GroupLieAlgebra IG G)) (a' : Submodule ℝ (GroupLieAlgebra IH H))
    (ha : ∀ X, X ∈ a ↔ u X ∈ a')
    (A : Subgroup G) (A' : Subgroup H)
    (hA : A = Subgroup.centralizer (exponentialSubgroup (M := IG) a : Set G))
    (hA' : A' = Subgroup.centralizer (exponentialSubgroup (M := IH) a' : Set H))
    (K : Subgroup G) (K' : Subgroup H)
    [ChartedSpace V K] [LieGroup IV ∞ K] [CompactSpace K]
    [ChartedSpace W K'] [LieGroup IW ∞ K']
    (L : Subgroup G) (L' : Subgroup H) (hL : C[K] = L) (hL' : C[K'] = L')
    [ChartedSpace V L] [LieGroup IV ∞ L] [CompactSpace L]
    [ChartedSpace W L'] [LieGroup IW ∞ L'] [CompactSpace L']
    (hK : ContMDiff IV IG ∞ K.subtype) (hK' : ContMDiff IW IH ∞ K'.subtype)
    (hKS : ContMDiff IV IG ∞ L.subtype) (hKS' : ContMDiff IW IH ∞ L'.subtype)
    (hi : Function.Injective (d[IW, IH, L'.subtype]))
    (hLie : ∀ X, X ∈ (d[IV, IG, K.subtype]).range ↔ u X ∈ (d[IW, IH, K'.subtype]).range)
    (γ : ι → ℝ → L) (η : ι → ℝ → L')
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) IV ∞ (γ i)) (hη : ∀ i, ContMDiff 𝓘(ℝ, ℝ) IW ∞ (η i))
    (hγ₀ : ∀ i, γ i 0 = 1) (hη₀ : ∀ i, η i 0 = 1)
    (hγm : ∀ i s t, γ i (s + t) = γ i s * γ i t)
    (hηm : ∀ i s t, η i (s + t) = η i s * η i t)
    (hZ : ∀ i, d[IW, IH, L'.subtype] (rootCompactGenerator (I := IW) (η i) (hη₀ i)) =
      u (d[IV, IG, L.subtype] (rootCompactGenerator (I := IV) (γ i) (hγ₀ i))))
    (v' : ι → ↥(N[A', L'])) (hv' : ∀ i, (v' i).val = (η i (Real.pi / 2)).val) :
    ∃ (q : Q[A, L] ≃* Q[A', L']) (v : ι → ↥(N[A, L])),
      (∀ i, (v i).val = (γ i (Real.pi / 2)).val) ∧
      (∀ i, q (QuotientGroup.mk (v i)) = QuotientGroup.mk (v' i)) ∧
      ∀ (w : Q[A', L'] ≃* P.weylGroup),
        SphericalPetiteClassification P b A L
            (fun i ↦ rootCompactGenerator (I := IV) (γ i) (hγ₀ i)) (q.trans w) ↔
          SphericalPetiteClassification P b A' L'
            (fun i ↦ rootCompactGenerator (I := IW) (η i) (hη₀ i)) w := by
  subst L
  subst L'
  have hCa : a.comap (d[IS, IG, f]) = a'.comap (d[IS, IH, g]) := by
    ext X
    change d[IS, IG, f] X ∈ a ↔ d[IS, IH, g] X ∈ a'
    rw [hu]
    exact ha _
  have hAB : A.comap f = A'.comap g := by
    rw [hA, hA']
    exact centralizer_exponentialSubgroup_comap_eq_of_bijective_differential f g
      hfd.contMDiff hgd.contMDiff (hfd.mfderivToContinuousLinearEquiv (by simp) 1).bijective
      (hgd.mfderivToContinuousLinearEquiv (by simp) 1).bijective a a' hCa
  have hk : (d[IV, IG, K.subtype]).range.comap (d[IS, IG, f]) =
      (d[IW, IH, K'.subtype]).range.comap (d[IS, IH, g]) := by
    ext X
    change d[IS, IG, f] X ∈ (d[IV, IG, K.subtype]).range ↔
      d[IS, IH, g] X ∈ (d[IW, IH, K'.subtype]).range
    rw [hu]
    exact hLie _
  let D := C[K.comap f]
  obtain ⟨hfD, hgD, hDC, cD, fD, gD, lD, hdf, hdg, hfv, hgv, hDi⟩ :=
    exists_common_compactIdentity_projections f g hf hg hfs hfd hgd K K' hK hK' hk
  letI : CompactSpace D := hDC
  letI : ChartedSpace V D := cD
  letI : LieGroup IV ∞ D := lD
  have hfEq : (C[K]).subtype.comp fD = f.comp D.subtype := MonoidHom.ext hfv
  have hgEq : (C[K']).subtype.comp gD = g.comp D.subtype := MonoidHom.ext hgv
  have hY (i : ι) := exists_common_compact_tangent_of_ambient_comparison f g
    hfd.contMDiff hgd.contMDiff C[K] C[K'] D hKS hKS' hDi fD gD hfEq hgEq
    hdf hdg.contMDiff hi u hu (rootCompactGenerator (I := IV) (γ i) (hγ₀ i))
      (rootCompactGenerator (I := IW) (η i) (hη₀ i)) (hZ i)
  choose Z hZ₁ hZ₂ using hY
  exact exists_sphericalPetiteClassification_iff_of_common_central_cover_curves P b
    f g A C[K] A' C[K'] D
    (fun x _ ↦ hfs x) (fun x _ ↦ hgs x) hAB hfC hgC hfD hgD
    fD hfv hdf gD hgv hdg γ η hγ hη hγ₀ hη₀ hγm hηm Z hZ₁ hZ₂ v' hv'

end Langlands.RealCoveringGroups
