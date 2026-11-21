import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteCentralImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponential

/-! # Spherical petite types and the prescribed rotations on a common cover -/

noncomputable section

open LieGroups
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance sphericalPetiteCommonCoverCurvesRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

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

end Langlands.RealCoveringGroups
