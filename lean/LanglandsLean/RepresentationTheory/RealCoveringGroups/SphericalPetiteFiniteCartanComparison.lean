import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteCentralImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonCoverCartanCompactIdentity

/-! # Spherical petite classification under a finite Cartan comparison -/

noncomputable section

open LieGroups
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

section

variable {G H S EL EK EK' ι R X Y : Type*} [Group G] [Group H] [Group S]
  [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [NormedAddCommGroup EK'] [NormedSpace ℝ EK'] [FiniteDimensional ℝ EK']
  [Fintype R] [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing R ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

local notation "IL" => 𝓘(ℝ, EL)
local notation "IK" => 𝓘(ℝ, EK)
local notation "IK'" => 𝓘(ℝ, EK')
set_option quotPrecheck false in
local notation "N[" A "," K "]" => (K ⊓ Subgroup.normalizer (A : Set _))
set_option quotPrecheck false in
local notation "W[" A "," K "]" => ↥(N[A, K]) ⧸ (A).subgroupOf (N[A, K])

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- A common compact central cover transports the spherical petite
classification for two prescribed smooth one-parameter families with
matching tangent vectors. It sends the prescribed quarter-turn
classes to their matching quarter-turn classes.

Blueprint: unitary_shimura.common_cover_cartan_compact_identity
-/
theorem exists_sphericalPetiteClassification_iff_of_common_central_cover_curves
    (f : S →* G) (g : S →* H) (A K : Subgroup G) (A' K' : Subgroup H) (L : Subgroup S)
    (hA : A ≤ f.range) (hA' : A' ≤ g.range) (hB : A.comap f = A'.comap g)
    (hf : f.ker ≤ Subgroup.center S) (hg : g.ker ≤ Subgroup.center S)
    (hK : L.map f = K) (hK' : L.map g = K')
    [TopologicalSpace L] [ChartedSpace EL L] [LieGroup IL ∞ L] [T2Space L] [CompactSpace L]
    [TopologicalSpace K] [ChartedSpace EK K] [LieGroup IK ∞ K] [T2Space K] [CompactSpace K]
    [TopologicalSpace K'] [ChartedSpace EK' K'] [LieGroup IK' ∞ K'] [T2Space K'] [CompactSpace K']
    (p : L →* K) (hp : ∀ x : L, (p x).val = f x.val) (hd : IsLocalDiffeomorph IL IK ∞ p)
    (p' : L →* K') (hp' : ∀ x : L, (p' x).val = g x.val) (hd' : IsLocalDiffeomorph IL IK' ∞ p')
    (γ : ι → ℝ → K) (η : ι → ℝ → K')
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) IK ∞ (γ i)) (hη : ∀ i, ContMDiff 𝓘(ℝ, ℝ) IK' ∞ (η i))
    (hγ₀ : ∀ i, γ i 0 = 1) (hη₀ : ∀ i, η i 0 = 1)
    (hγmul : ∀ i s t, γ i (s + t) = γ i s * γ i t)
    (hηmul : ∀ i s t, η i (s + t) = η i s * η i t)
    (Y : ι → GroupLieAlgebra IL L)
    (hY : ∀ i, homLieDifferential (I := IL) (J := IK) p (Y i) = rootCompactGenerator (I := IK) (γ i) (hγ₀ i))
    (hY' : ∀ i, homLieDifferential (I := IL) (J := IK') p' (Y i) = rootCompactGenerator (I := IK') (η i) (hη₀ i))
    (v' : ι → ↥(N[A', K'])) (hv' : ∀ i, (v' i).val = (η i (Real.pi / 2)).val) :
    ∃ (q : W[A, K] ≃* W[A', K']) (v : ι → ↥(N[A, K])),
      (∀ i, (v i).val = (γ i (Real.pi / 2)).val) ∧
      (∀ i, q (QuotientGroup.mk (v i)) = QuotientGroup.mk (v' i)) ∧
      ∀ w : W[A', K'] ≃* P.weylGroup,
        SphericalPetiteClassification P b A K
            (fun i ↦ rootCompactGenerator (I := IK) (γ i) (hγ₀ i)) (q.trans w) ↔
          SphericalPetiteClassification P b A' K'
            (fun i ↦ rootCompactGenerator (I := IK') (η i) (hη₀ i)) w := by
  letI : CompleteSpace EL := FiniteDimensional.complete ℝ EL
  letI : CompleteSpace EK := FiniteDimensional.complete ℝ EK
  letI : CompleteSpace EK' := FiniteDimensional.complete ℝ EK'
  let u (i : ι) (t : ℝ) := lieGroupExp (I := IL) (t • Y i)
  have hpu (i : ι) (t : ℝ) : p (u i t) = γ i t := by
    change p (lieGroupExp (I := IL) (t • Y i)) = _
    rw [lieGroupExp_naturality p hd.contMDiff]
    change lieGroupExp (I := IK) (homLieDifferential (I := IL) (J := IK) p (t • Y i)) = _
    rw [map_smul, hY i]
    exact (oneParameter_eq_lieGroupExp (hγ i) (hγ₀ i) (hγmul i) t).symm
  have hpu' (i : ι) (t : ℝ) : p' (u i t) = η i t := by
    change p' (lieGroupExp (I := IL) (t • Y i)) = _
    rw [lieGroupExp_naturality p' hd'.contMDiff]
    change lieGroupExp (I := IK') (homLieDifferential (I := IL) (J := IK') p' (t • Y i)) = _
    rw [map_smul, hY' i]
    exact (oneParameter_eq_lieGroupExp (hη i) (hη₀ i) (hηmul i) t).symm
  obtain ⟨q, hq, hc⟩ := exists_sphericalPetiteClassification_iff_of_common_central_cover
    P b f g A A' hA hA' hB hf hg L K K' hK hK' p hp hd p' hp' hd' Y
  let t₀ := Real.pi / 2
  have hproj (i : ι) : g (u i t₀).val = (v' i).val :=
    (hp' (u i t₀)).symm.trans ((congrArg Subtype.val (hpu' i t₀)).trans (hv' i).symm)
  have hN (i : ι) :
      (u i t₀).val ∈ Subgroup.normalizer (A.comap f : Set S) := by
    rw [hB, ← Subgroup.comap_normalizer_eq_of_le_range hA']
    change g (u i t₀).val ∈ Subgroup.normalizer (A' : Set H)
    rw [hproj]
    exact (v' i).property.2
  let z (i : ι) : ↥(N[A.comap f, L]) := ⟨(u i t₀).val, (u i t₀).property, hN i⟩
  have hNv (i : ι) : (p (u i t₀)).val ∈ Subgroup.normalizer (A : Set G) := by
    have hz := hN i
    rw [← Subgroup.comap_normalizer_eq_of_le_range hA] at hz
    change f (u i t₀).val ∈ Subgroup.normalizer (A : Set G) at hz
    rwa [hp (u i t₀)]
  let v (i : ι) : ↥(N[A, K]) := ⟨(p (u i t₀)).val, (p (u i t₀)).property, hNv i⟩
  refine ⟨q, v, fun i ↦ congrArg Subtype.val (hpu i t₀),
    fun i ↦ hq (z i) (v i) (v' i) (hp (u i t₀)).symm (hproj i), ?_⟩
  intro w
  simpa only [hY, hY'] using hc w

end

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
