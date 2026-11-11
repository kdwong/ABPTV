import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactIdealCartanConjugacy
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactDifferentialDerivedIdeal

/-!
# Original compact conjugacy into the prescribed split Cartan of an ideal

Home node: unitary_shimura.original_ideal_split_conjugacy.
Optimization and conjugation occur in the original ambient group.
The original ideal and its prescribed split Cartan are retained.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance originalIdealSplitConjugacyRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {EG HG G EK HK K A : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [T2Space G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [IK.Boundaryless]
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]
  [T2Space K] [CompactSpace K] [ConnectedSpace K]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]

local notation "L" => GroupLieAlgebra IG G

local instance originalIdealSplitConjugacyTargetFinite : FiniteDimensional ℝ L := by
  change FiniteDimensional ℝ EG
  infer_instance

/-- The actual original compact action conjugates an anti-fixed vector
in an original ideal into the prescribed original split Cartan of that ideal.

Blueprint: unitary_shimura.original_ideal_split_conjugacy
-/
theorem exists_compact_ideal_adjoint_mem_splitCartan
    [HasCentralRadical ℝ L]
    (p : K →* G) (hp : ContMDiff IK IG ∞ p)
    (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    (θ : MulAut G) (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG IG ∞ θ.symm)
    (hpf : ∀ k, θ (p k) = p k)
    (hrange : LinearMap.range (LieGroups.homLieHom p hp).toLinearMap =
      (fixedLieSubalgebra (mulAutDifferential θ hs hi)).toSubmodule)
    (hZ : ∀ Z ∈ center ℝ L, mulAutDifferential θ hs hi Z = -Z)
    (hθ : IsCartanInvolution (derivedLieEquiv (mulAutDifferential θ hs hi)))
    (Q : LieIdeal ℝ L) (θQ : Q ≃ₗ⁅ℝ⁆ Q)
    (hθincl : ∀ X : Q, (θQ X : L) = mulAutDifferential θ hs hi (X : L))
    (a : LieSubalgebra ℝ Q)
    (ha : ∀ H : a, θQ (H : Q) = -(H : Q))
    (H : a) (hH : ∀ Y : Q, ⁅(H : Q), Y⁆ = 0 ↔ Y ∈ a)
    (X : Q) (hX : θQ X = -X) :
    ∃ (k : K) (c : Q ≃ₗ⁅ℝ⁆ Q),
      (∀ Y : Q, (c Y : L) = LieGroups.lieAdjoint (I := IG) (p k) (Y : L)) ∧
      (∀ Y : Q, θQ (c Y) = c (θQ Y)) ∧ c X ∈ a := by
  let : CompleteSpace EG := FiniteDimensional.complete ℝ EG
  let : CompleteSpace EK := FiniteDimensional.complete ℝ EK
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  let : Finite ρ.ker := by rw [ρ.ker_eq_bot_iff.mpr hρi]; infer_instance
  let ϑ := mulAutDifferential θ hs hi
  let B := killingForm ℝ L
  let C := p.range
  have hdi : Function.Injective (LieGroups.homLieDifferential
      (I := IG) (J := 𝓘(ℝ, A)) ρ) := injective_mfderiv_of_finite_ker ρ hρ
  have hskew (U V W : L) : B ⁅U, V⁆ W = -B V ⁅U, W⁆ :=
    LieModule.traceForm_apply_lie_apply' ℝ L L U V W
  have hB (U Z Y : L) : B U ⁅Z, Y⁆ = -B ⁅U, Y⁆ Z := by
    calc
      B U ⁅Z, Y⁆ = -B U ⁅Y, Z⁆ := by rw [← lie_skew Z Y, map_neg]
      _ = B ⁅Y, U⁆ Z := (hskew Y U Z).symm
      _ = -B ⁅U, Y⁆ Z := by rw [← lie_skew Y U, map_neg]; rfl
  have hdef (Y : L) (hY : ϑ Y = Y) (hzero : B Y Y = 0) : Y = 0 := by
    by_contra hne
    have hh := killingForm_neg_on_fixed_of_reductive ϑ hZ hθ Y
      ((mem_fixedLieSubalgebra ϑ Y).mpr hY) hne
    rw [hzero] at hh
    exact (lt_irrefl 0) hh
  have hC : IsCompact (C : Set G) := isCompact_range hp.continuous
  have hexp (Y : L) (hY : ϑ Y = Y) (t : ℝ) :
      lieGroupExp (I := IG) (t • Y) ∈ C := by
    have hm : Y ∈ LinearMap.range (LieGroups.homLieHom p hp).toLinearMap := by
      rw [hrange]
      exact (mem_fixedLieSubalgebra ϑ Y).mpr hY
    obtain ⟨Z, hZ⟩ := hm
    change (LieGroups.homLieHom p hp) Z = Y at hZ
    refine ⟨lieGroupExp (I := IK) (t • Z), ?_⟩
    rw [lieGroupExp_naturality p hp]
    change lieGroupExp (I := IG) ((LieGroups.homLieHom p hp) (t • Z)) = _
    rw [map_smul, hZ]
  have hcomm (g : G) (hg : g ∈ C) (Y : L) :
      ϑ (LieGroups.lieAdjoint (I := IG) g Y) =
        LieGroups.lieAdjoint (I := IG) g (ϑ Y) := by
    obtain ⟨k, rfl⟩ := hg
    change LieGroups.homLieDifferential (I := IG) (J := IG) θ.toMonoidHom
      (LieGroups.lieAdjoint (I := IG) (p k) Y) = _
    rw [LieGroups.homLieDifferential_adjoint θ.toMonoidHom hs]
    change LieGroups.lieAdjoint (I := IG) (θ (p k)) (ϑ Y) =
      LieGroups.lieAdjoint (I := IG) (p k) (ϑ Y)
    rw [hpf k]
  have hHanti : ϑ ((H : Q) : L) = -((H : Q) : L) := by
    rw [← hθincl, ha H]
    rfl
  have hXanti : ϑ (X : L) = -(X : L) := by rw [← hθincl, hX]; rfl
  obtain ⟨g, hg, hzero⟩ := exists_lieAdjoint_lie_eq_zero_of_cartan_involution
    ρ hρ hdi ϑ B hB hdef C hC hexp hcomm ((H : Q) : L) (X : L) hHanti hXanti
  obtain ⟨k, rfl⟩ := hg
  let aG := LieGroups.lieAdjointEquiv (I := IG) (p k)
  have hQa : Q.toLieSubalgebra.map aG.toLieHom = Q.toLieSubalgebra := by
    apply LieSubalgebra.toSubmodule_injective
    exact lieAdjoint_map_ideal_eq_of_connected p hp ρ hρ hρi Q k
  let c : Q ≃ₗ⁅ℝ⁆ Q := aG.ofSubalgebras Q.toLieSubalgebra Q.toLieSubalgebra hQa
  have hc (Y : Q) : (c Y : L) = LieGroups.lieAdjoint (I := IG) (p k) (Y : L) := rfl
  refine ⟨k, c, hc, ?_, (hH (c X)).mp ?_⟩
  · intro Y
    apply Subtype.ext
    rw [hθincl, hc, hc]
    change ϑ (LieGroups.lieAdjoint (I := IG) (p k) (Y : L)) = _
    rw [hcomm (p k) ⟨k, rfl⟩, ← hθincl]
  · apply Subtype.ext
    change ⁅((H : Q) : L), (c X : L)⁆ = 0
    rw [hc]
    exact hzero

end Langlands.RealCoveringGroups
