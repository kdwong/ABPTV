import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactAdjointVariation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRegularElement
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanDecomposition
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # Compact adjoint orbits and a self-centralizing span -/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {E H K A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K]
  [BoundarylessManifold I K] [T2Space K]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

local instance compactAdjointConjugacyRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local notation "𝔨" => GroupLieAlgebra I K
local notation "IA" => 𝓘(ℝ, A)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
private theorem exists_lieAdjoint_stationary_pairing
    (ρ : K →* Aˣ) (hρ : ContMDiff I IA ∞ ρ)
    (hρi : Function.Injective (LieGroups.homLieDifferential (I := I) (J := IA) ρ))
    (B : LinearMap.BilinForm ℝ 𝔨) (C : Subgroup K) (hC : IsCompact (C : Set K))
    (U : Submodule ℝ 𝔨)
    (hCexp : ∀ Z ∈ U, ∀ t : ℝ, lieGroupExp (I := I) (t • Z) ∈ C)
    (T X : 𝔨) :
    ∃ k ∈ C, ∀ Z ∈ U, B T ⁅Z, LieGroups.lieAdjoint (I := I) k X⁆ = 0 := by
  let : FiniteDimensional ℝ 𝔨 := by
    change FiniteDimensional ℝ E
    infer_instance
  obtain ⟨hcont, hderiv⟩ := continuous_lieAdjoint_and_hasDerivAt_of_injective_differential ρ hρ hρi
  let F (k : K) := B T (LieGroups.lieAdjoint (I := I) k X)
  let BT : E →L[ℝ] ℝ := ((B T : E →ₗ[ℝ] ℝ)).toContinuousLinearMap
  have hF : Continuous F := BT.continuous.comp (hcont X)
  obtain ⟨k, hk, hmax⟩ := hC.exists_isMaxOn ⟨1, C.one_mem⟩ hF.continuousOn
  let Y : 𝔨 := LieGroups.lieAdjoint (I := I) k X
  refine ⟨k, hk, fun Z hZ ↦ ?_⟩
  let p (t : ℝ) := lieGroupExp (I := I) (t • Z)
  let f (t : ℝ) := B T (LieGroups.lieAdjoint (I := I) (p t) Y)
  have hf (t : ℝ) : f t = F (p t * k) := by
    simp only [F, f, Y, LieGroups.lieAdjoint_mul, ContinuousLinearMap.comp_apply]
  have hf0 : f 0 = F k := by rw [hf, show p 0 = 1 by simp [p, lieGroupExp_zero], one_mul]
  have hm : IsLocalMax f 0 := Filter.Eventually.of_forall (fun t ↦ by
    change f t ≤ f 0
    rw [hf t, hf0]
    exact hmax (C.mul_mem (hCexp Z hZ t) hk))
  have hd : HasDerivAt f (B T ⁅Z, Y⁆) 0 :=
    BT.hasFDerivAt.comp_hasDerivAt 0 (hderiv Z Y)
  exact hm.hasDerivAt_eq_zero hd

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
private theorem exists_lieAdjoint_mem_selfCentralizing_span_of_subgroup
    (ρ : K →* Aˣ) (hρ : ContMDiff I IA ∞ ρ)
    (hρi : Function.Injective (LieGroups.homLieDifferential (I := I) (J := IA) ρ))
    (B : LinearMap.BilinForm ℝ 𝔨) (hs : B.IsSymm) (hp : ∀ v ≠ 0, 0 < B v v)
    (hB : ∀ k : K, ∀ X Y : 𝔨,
      B (LieGroups.lieAdjoint (I := I) k X) (LieGroups.lieAdjoint (I := I) k Y) = B X Y)
    (C : Subgroup K) (hC : IsCompact (C : Set K)) (U : LieSubalgebra ℝ 𝔨)
    (hCexp : ∀ Z ∈ U, ∀ t : ℝ, lieGroupExp (I := I) (t • Z) ∈ C)
    (hU : ∀ k ∈ C, ∀ X ∈ U, LieGroups.lieAdjoint (I := I) k X ∈ U)
    {ι : Type*} (s : Finset ι) (z : ι → 𝔨) (hz : ∀ j ∈ s, z j ∈ U)
    (hcentral : ∀ X ∈ U, (∀ j ∈ s, ⁅z j, X⁆ = 0) ↔
      X ∈ Submodule.span ℝ (z '' (↑s : Set ι))) (X : 𝔨) (hX : X ∈ U) :
    ∃ k ∈ C, LieGroups.lieAdjoint (I := I) k X ∈ Submodule.span ℝ (z '' (↑s : Set ι)) := by
  let : FiniteDimensional ℝ 𝔨 := by
    change FiniteDimensional ℝ E
    infer_instance
  obtain ⟨_, hderiv⟩ := continuous_lieAdjoint_and_hasDerivAt_of_injective_differential ρ hρ hρi
  let b : LinearMap.BilinForm ℝ E := B
  let b' := b.toContinuousBilinearMap
  have hskew (T U V : 𝔨) : B ⁅T, U⁆ V = -B U ⁅T, V⁆ := by
    let c (t : ℝ) := lieGroupExp (I := I) (t • T)
    let u (t : ℝ) : E := LieGroups.lieAdjoint (I := I) (c t) U
    let v (t : ℝ) : E := LieGroups.lieAdjoint (I := I) (c t) V
    have hu0 : u 0 = U := by
      simp only [u, c, zero_smul, lieGroupExp_zero, LieGroups.lieAdjoint_one,
        ContinuousLinearMap.id_apply]
    have hv0 : v 0 = V := by
      simp only [v, c, zero_smul, lieGroupExp_zero, LieGroups.lieAdjoint_one,
        ContinuousLinearMap.id_apply]
    have du : HasDerivAt u ((⁅T, U⁆ : 𝔨) : E) 0 := hderiv T U
    have dv : HasDerivAt v ((⁅T, V⁆ : 𝔨) : E) 0 := hderiv T V
    have h : HasDerivAt (fun t ↦ B (u t) (v t)) (B ⁅T, U⁆ (v 0) + B (u 0) ⁅T, V⁆) 0 :=
      (b'.hasFDerivAt.comp_hasDerivAt 0 du).clm_apply dv
    have he : (fun t ↦ B (u t) (v t)) = fun _ : ℝ ↦ B U V := funext fun t ↦ hB (c t) U V
    rw [he, hu0, hv0] at h
    have hz := h.unique (hasDerivAt_const (0 : ℝ) (B U V))
    linarith only [hz]
  let W := Submodule.span ℝ (z '' (↑s : Set ι))
  have hW : W ≤ U.toSubmodule := Submodule.span_le.mpr (by
    rintro _ ⟨j, hj, rfl⟩
    exact hz j hj)
  have hcomm (U : 𝔨) (hU : U ∈ W) (V : 𝔨) (hV : V ∈ W) : ⁅U, V⁆ = 0 := by
    have hZ := (hcentral V (hW hV)).mpr hV
    have hle : W ≤ LinearMap.ker (LieAlgebra.ad ℝ 𝔨 V) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      change ⁅V, z j⁆ = 0
      rw [← lie_skew V (z j), hZ j hj, neg_zero]
    have hVU : ⁅V, U⁆ = 0 := hle hU
    rw [← lie_skew U V, hVU, neg_zero]
  obtain ⟨T, hTW, hT⟩ := exists_element_centralizer_eq_common_centralizer B hs hp hskew s z hcomm
  obtain ⟨k, hk, hzero⟩ := exists_lieAdjoint_stationary_pairing ρ hρ hρi B C hC U.toSubmodule hCexp T X
  let Y : 𝔨 := LieGroups.lieAdjoint (I := I) k X
  have hYU : Y ∈ U := hU k hk X hX
  have hpair (Z : 𝔨) : B T ⁅Z, Y⁆ = -B ⁅T, Y⁆ Z := calc
    B T ⁅Z, Y⁆ = -B T ⁅Y, Z⁆ := by
      exact (congrArg (B T) (lie_skew Z Y).symm).trans ((B T).map_neg _)
    _ = B ⁅Y, T⁆ Z := (hskew Y T Z).symm
    _ = -B ⁅T, Y⁆ Z := by
      exact (congrArg (fun V : 𝔨 ↦ B V Z) (lie_skew Y T).symm).trans
        (congrArg (fun f : 𝔨 →ₗ[ℝ] ℝ ↦ f Z) (B.map_neg _))
  have hTY : ⁅T, Y⁆ = 0 := by
    by_contra hne
    have hb := hp ⁅T, Y⁆ hne
    have h := hpair ⁅T, Y⁆
    rw [hzero _ (U.lie_mem (hW hTW) hYU)] at h
    linarith only [hb, h]
  exact ⟨k, hk, (hcentral Y hYU).mp ((hT Y).mp hTY)⟩

/-- For a compact Lie group with a positive definite adjoint-invariant form
and a smooth linear realization with injective differential, every adjoint
orbit meets a span equal to the common centralizer of its finite generators.

Blueprint: unitary_shimura.compact_adjoint_conjugacy
-/
theorem exists_lieAdjoint_mem_selfCentralizing_span [CompactSpace K]
    (ρ : K →* Aˣ) (hρ : ContMDiff I IA ∞ ρ)
    (hρi : Function.Injective (LieGroups.homLieDifferential (I := I) (J := IA) ρ))
    (B : LinearMap.BilinForm ℝ 𝔨) (hs : B.IsSymm) (hp : ∀ v ≠ 0, 0 < B v v)
    (hB : ∀ k : K, ∀ X Y : 𝔨,
      B (LieGroups.lieAdjoint (I := I) k X) (LieGroups.lieAdjoint (I := I) k Y) = B X Y)
    {ι : Type*} (s : Finset ι) (z : ι → 𝔨)
    (hcentral : ∀ X : 𝔨, (∀ j ∈ s, ⁅z j, X⁆ = 0) ↔
      X ∈ Submodule.span ℝ (z '' (↑s : Set ι))) (X : 𝔨) :
    ∃ k : K, LieGroups.lieAdjoint (I := I) k X ∈ Submodule.span ℝ (z '' (↑s : Set ι)) := by
  obtain ⟨k, _, hk⟩ := exists_lieAdjoint_mem_selfCentralizing_span_of_subgroup
    ρ hρ hρi B hs hp hB ⊤ isCompact_univ ⊤ (fun _ _ _ ↦ Subgroup.mem_top _)
    (fun _ _ _ _ ↦ LieSubalgebra.mem_top _) s z (fun _ _ ↦ LieSubalgebra.mem_top _)
    (fun Y _ ↦ hcentral Y) X (LieSubalgebra.mem_top _)
  exact ⟨k, hk⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- In the Lie algebra fixed by the adjoint action of an element of a
compact group, conjugation by its centralizer carries each vector into
the span of a finite family that equals its common centralizer there.

Blueprint: unitary_shimura.compact_adjoint_conjugacy
-/
theorem exists_lieAdjoint_mem_selfCentralizing_span_of_commute [CompactSpace K]
    (ρ : K →* Aˣ) (hρ : ContMDiff I IA ∞ ρ)
    (hρi : Function.Injective (LieGroups.homLieDifferential (I := I) (J := IA) ρ))
    (B : LinearMap.BilinForm ℝ 𝔨) (hs : B.IsSymm) (hp : ∀ v ≠ 0, 0 < B v v)
    (hB : ∀ k : K, ∀ X Y : 𝔨,
      B (LieGroups.lieAdjoint (I := I) k X) (LieGroups.lieAdjoint (I := I) k Y) = B X Y)
    (m : K) {ι : Type*} (s : Finset ι) (z : ι → 𝔨)
    (hz : ∀ j ∈ s, LieGroups.lieAdjoint (I := I) m (z j) = z j)
    (hcentral : ∀ Y : 𝔨, LieGroups.lieAdjoint (I := I) m Y = Y →
      ((∀ j ∈ s, ⁅z j, Y⁆ = 0) ↔ Y ∈ Submodule.span ℝ (z '' (↑s : Set ι))))
    (X : 𝔨) (hX : LieGroups.lieAdjoint (I := I) m X = X) :
    ∃ k : K, Commute k m ∧
      LieGroups.lieAdjoint (I := I) k X ∈ Submodule.span ℝ (z '' (↑s : Set ι)) := by
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup I ∞
  let C := Subgroup.centralizer ({m} : Set K)
  let U := fixedLieSubalgebra (LieGroups.lieAdjointEquiv (I := I) m)
  have hmem (Y : 𝔨) : Y ∈ U ↔ LieGroups.lieAdjoint (I := I) m Y = Y :=
    mem_fixedLieSubalgebra _ _
  have hC : IsCompact (C : Set K) := (Set.isClosed_centralizer ({m} : Set K)).isCompact
  have hexp (Z : 𝔨) (hZ : Z ∈ U) (t : ℝ) : lieGroupExp (I := I) (t • Z) ∈ C := by
    have h := lieGroupExp_naturality (MulAut.conj m).toMonoidHom
      (LieGroups.contMDiff_conjugation (I := I) m) (t • Z)
    change m * lieGroupExp (I := I) (t • Z) * m⁻¹ =
      lieGroupExp (I := I) (LieGroups.lieAdjoint (I := I) m (t • Z)) at h
    rw [map_smul, (hmem Z).mp hZ] at h
    exact Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp h).symm
  have hU (k : K) (hk : k ∈ C) (Y : 𝔨) (hY : Y ∈ U) :
      LieGroups.lieAdjoint (I := I) k Y ∈ U := by
    apply (hmem _).mpr
    have h := congrArg (fun u : K ↦ LieGroups.lieAdjoint (I := I) u Y)
      (Subgroup.mem_centralizer_singleton_iff.mp hk).symm
    simpa only [LieGroups.lieAdjoint_mul, ContinuousLinearMap.comp_apply, (hmem Y).mp hY] using h
  obtain ⟨k, hk, hkX⟩ := exists_lieAdjoint_mem_selfCentralizing_span_of_subgroup
    ρ hρ hρi B hs hp hB C hC U hexp hU s z (fun j hj ↦ (hmem _).mpr (hz j hj))
    (fun Y hY ↦ hcentral Y ((hmem Y).mp hY)) X ((hmem X).mpr hX)
  exact ⟨k, Subgroup.mem_centralizer_singleton_iff.mp hk, hkX⟩

set_option backward.isDefEq.respectTransparency false in
/-- If a compact subgroup preserves the minus-one eigenspace and contains
the exponentials of the fixed Lie algebra, every vector in the minus-one
eigenspace can be conjugated to commute with a prescribed vector there.
The invariant form must be definite on the fixed Lie algebra.

Blueprint: unitary_shimura.compact_adjoint_conjugacy
-/
theorem exists_lieAdjoint_lie_eq_zero_of_cartan_involution
    (ρ : K →* Aˣ) (hρ : ContMDiff I IA ∞ ρ)
    (hρi : Function.Injective (LieGroups.homLieDifferential (I := I) (J := IA) ρ))
    (ϑ : 𝔨 ≃ₗ⁅ℝ⁆ 𝔨) (B : LinearMap.BilinForm ℝ 𝔨)
    (hB : ∀ H Z Y : 𝔨, B H ⁅Z, Y⁆ = -B ⁅H, Y⁆ Z)
    (hdef : ∀ Z : 𝔨, ϑ Z = Z → B Z Z = 0 → Z = 0)
    (C : Subgroup K) (hC : IsCompact (C : Set K))
    (hCexp : ∀ Z : 𝔨, ϑ Z = Z → ∀ t : ℝ, lieGroupExp (I := I) (t • Z) ∈ C)
    (hCfix : ∀ k ∈ C, ∀ X : 𝔨,
      ϑ (LieGroups.lieAdjoint (I := I) k X) = LieGroups.lieAdjoint (I := I) k (ϑ X))
    (H X : 𝔨) (hH : ϑ H = -H) (hX : ϑ X = -X) :
    ∃ k ∈ C, ⁅H, LieGroups.lieAdjoint (I := I) k X⁆ = 0 := by
  let U := fixedLieSubalgebra ϑ
  obtain ⟨k, hk, hpair⟩ := exists_lieAdjoint_stationary_pairing ρ hρ hρi B C hC U.toSubmodule
    (fun Z hZ ↦ hCexp Z ((mem_fixedLieSubalgebra ϑ Z).mp hZ)) H X
  let Y := LieGroups.lieAdjoint (I := I) k X
  have hY : ϑ Y = -Y := by
    change ϑ (LieGroups.lieAdjoint (I := I) k X) = _
    rw [hCfix k hk X, hX, map_neg]
  have hfix : ϑ ⁅H, Y⁆ = ⁅H, Y⁆ := by
    simp only [LieEquiv.map_lie, hH, hY, neg_lie, lie_neg, neg_neg]
  have hzero : B H ⁅⁅H, Y⁆, Y⁆ = 0 :=
    hpair ⁅H, Y⁆ ((mem_fixedLieSubalgebra ϑ _).mpr hfix)
  rw [hB] at hzero
  exact ⟨k, hk, hdef _ hfix (neg_eq_zero.mp hzero)⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- If the bilinear form is positive definite on an invariant Lie
subalgebra, its two abelian subalgebras that are their own centralizers
are conjugate by a compact subgroup containing the one-parameter
subgroups generated by the invariant Lie subalgebra.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_lieAdjoint_maps_selfCentralizing_subalgebras
    (ρ : K →* Aˣ) (hρ : ContMDiff I IA ∞ ρ)
    (hρi : Function.Injective (LieGroups.homLieDifferential (I := I) (J := IA) ρ))
    (B : LinearMap.BilinForm ℝ 𝔨) (hs : B.IsSymm)
    (hskew : ∀ X Y Z : 𝔨, B ⁅X, Y⁆ Z = -B Y ⁅X, Z⁆)
    (C : Subgroup K) (hC : IsCompact (C : Set K)) (U : LieSubalgebra ℝ 𝔨)
    (hp : ∀ X ∈ U, X ≠ 0 → 0 < B X X)
    (hCexp : ∀ Z ∈ U, ∀ t : ℝ, lieGroupExp (I := I) (t • Z) ∈ C)
    (hU : ∀ k ∈ C, ∀ X ∈ U, LieGroups.lieAdjoint (I := I) k X ∈ U)
    (t₁ t₂ : LieSubalgebra ℝ 𝔨) (ht₁ : t₁ ≤ U) (ht₂ : t₂ ≤ U)
    (hc₁ : ∀ X ∈ U, (∀ Y ∈ t₁, ⁅X, Y⁆ = 0) ↔ X ∈ t₁)
    (hc₂ : ∀ X ∈ U, (∀ Y ∈ t₂, ⁅X, Y⁆ = 0) ↔ X ∈ t₂) :
    ∃ k ∈ C, t₁.map (LieGroups.lieAdjointEquiv (I := I) k).toLieHom = t₂ := by
  classical
  let : FiniteDimensional ℝ 𝔨 := inferInstanceAs (FiniteDimensional ℝ E)
  have hregular (t : LieSubalgebra ℝ 𝔨) (ht : t ≤ U)
      (hc : ∀ X ∈ U, (∀ Y ∈ t, ⁅X, Y⁆ = 0) ↔ X ∈ t) :
      ∃ T ∈ t, ∀ X ∈ U, ⁅T, X⁆ = 0 ↔ X ∈ t := by
    let T := t.toSubmodule.comap U.incl.toLinearMap
    let e := Module.finBasis ℝ T
    let z (j : Fin (Module.finrank ℝ T)) : U := e j
    let s : Finset (Fin (Module.finrank ℝ T)) := Finset.univ
    have hz : Submodule.span ℝ (z '' (↑s : Set _)) = T := by
      rw [show s = Finset.univ from rfl, Finset.coe_univ, Set.image_univ]
      change Submodule.span ℝ (Set.range (T.subtype ∘ e)) = T
      rw [Set.range_comp, ← Submodule.map_span, e.span_eq, Submodule.map_top,
        Submodule.range_subtype]
    let B' := B.compl₁₂ U.incl.toLinearMap U.incl.toLinearMap
    have hcomm (x : U) (hx : x ∈ T) (y : U) (hy : y ∈ T) : ⁅x, y⁆ = 0 :=
      Subtype.ext ((hc (x : 𝔨) x.property).mpr hx (y : 𝔨) hy)
    obtain ⟨R, hR, hRreg⟩ := exists_element_centralizer_eq_common_centralizer B'
      ⟨fun x y ↦ hs.eq (x : 𝔨) (y : 𝔨)⟩
      (fun x hx ↦ hp (x : 𝔨) x.property (fun h ↦ hx (Subtype.ext h)))
      (fun x y w ↦ hskew (x : 𝔨) (y : 𝔨) (w : 𝔨))
      s z (by rw [hz]; exact hcomm)
    have hRt : (R : 𝔨) ∈ t := by
      change R ∈ T
      rwa [hz] at hR
    refine ⟨R, hRt, fun X hX ↦ ⟨?_, ?_⟩⟩
    · intro hRX
      let Y : U := ⟨X, hX⟩
      have hcY : ⁅R, Y⁆ = 0 := Subtype.ext hRX
      have hZ := (hRreg Y).mp hcY
      have hker : T ≤ (LieAlgebra.ad ℝ U Y).ker := by
        rw [← hz]
        apply Submodule.span_le.mpr
        rintro _ ⟨j, hj, rfl⟩
        change ⁅Y, z j⁆ = 0
        rw [← lie_skew, hZ j hj, neg_zero]
      apply (hc X hX).mp
      intro W hW
      have hW' : (⟨W, ht hW⟩ : U) ∈ T := hW
      have hh : ⁅Y, (⟨W, ht hW⟩ : U)⁆ = 0 := hker hW'
      exact congrArg Subtype.val hh
    · intro hXt
      exact (hc (R : 𝔨) R.property).mpr hRt X hXt
  obtain ⟨X, hX, hx⟩ := hregular t₁ ht₁ hc₁
  obtain ⟨T, hT, ht⟩ := hregular t₂ ht₂ hc₂
  obtain ⟨k, hk, hzero⟩ := exists_lieAdjoint_stationary_pairing
    ρ hρ hρi B C hC U.toSubmodule hCexp T X
  let g := LieGroups.lieAdjointEquiv (I := I) k
  let Y := g X
  have hYU : Y ∈ U := hU k hk X (ht₁ hX)
  have hTY : ⁅T, Y⁆ = 0 := by
    by_contra hn
    let Z := ⁅T, Y⁆
    have h := hzero Z (U.lie_mem (ht₂ hT) hYU)
    change B T ⁅Z, Y⁆ = 0 at h
    have hpZ := hp Z (U.lie_mem (ht₂ hT) hYU) hn
    have he : B T ⁅Z, Y⁆ = - B ⁅T, Y⁆ Z := by
      rw [← lie_skew Z Y, map_neg, ← hskew, ← lie_skew Y T, map_neg, LinearMap.neg_apply]
    change B T ⁅Z, Y⁆ = - B Z Z at he
    linarith only [h, hpZ, he]
  have hYt : Y ∈ t₂ := (ht Y hYU).mp hTY
  have hpre (Z : 𝔨) (hZ : Z ∈ t₂) : g.symm Z ∈ t₁ := by
    have hzU : g.symm Z ∈ U := by
      rw [← LieGroups.lieAdjointEquiv_inv]
      exact hU k⁻¹ (C.inv_mem hk) Z (ht₂ hZ)
    apply (hx (g.symm Z) hzU).mp
    apply g.injective
    change g ⁅X, g.symm Z⁆ = g (0 : 𝔨)
    rw [g.map_lie, g.apply_symm_apply, map_zero]
    exact (hc₂ Y hYU).mpr hYt Z hZ
  have hle : t₂ ≤ t₁.map g.toLieHom := by
    intro Z hZ
    exact ⟨g.symm Z, hpre Z hZ, g.apply_symm_apply Z⟩
  refine ⟨k, hk, le_antisymm ?_ hle⟩
  rintro _ ⟨W, hW, rfl⟩
  apply (hc₂ (g W) (hU k hk W (ht₁ hW))).mp
  intro Z hZ
  rw [← g.apply_symm_apply Z, ← g.map_lie]
  rw [(hc₁ W (ht₁ hW)).mpr hW (g.symm Z) (hpre Z hZ), map_zero]

end Langlands.RealCoveringGroups
