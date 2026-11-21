import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviCompactCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLinearLeviFullFactorUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviBorelNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviEquation82b
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviFactorCentralIsogeny

/-! # Equation (8.3)(b) with the original normalized inducing actions -/

noncomputable section

open LieAlgebra IsKilling LieGroups LieModule Representation Topology
open scoped Classical ContDiff DirectSum Manifold

namespace Langlands.RealCoveringGroups

local notation "Chart" E:arg => 𝓘(ℝ, E)
local notation "Tangent" E:arg G:arg => GroupLieAlgebra (Chart E) G

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] tangentFiniteDimensional
  realVectorGroupChartedSpace realVectorGroupLieGroup
  openSubgroupChartedSpace openSubgroupLieGroup

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
/-- For the original linear Levi and the prescribed simple-factor
multiplication, the normalized distinguished constituent is unitarizable
exactly when the central parameter is purely imaginary and the normalized
constituents of the full simple factors are unitarizable. The coefficient
on each factor is the restriction of the original compact character.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem originalLinearLevi_equation83b_of_simpleFactors
    {ι G E E_B E_I E_L J_L W_L V EndA : Type} [Fintype ι] [decIndex : DecidableEq ι]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E_B] [NormedSpace ℝ E_B] [FiniteDimensional ℝ E_B] [CompleteSpace E_B]
    [NormedAddCommGroup E_I] [NormedSpace ℝ E_I] [FiniteDimensional ℝ E_I] [CompleteSpace E_I]
    [NormedAddCommGroup E_L] [NormedSpace ℝ E_L] [FiniteDimensional ℝ E_L] [CompleteSpace E_L]
    [NormedAddCommGroup J_L] [NormedSpace ℝ J_L] [FiniteDimensional ℝ J_L] [CompleteSpace J_L]
    [NormedAddCommGroup W_L] [NormedSpace ℝ W_L] [FiniteDimensional ℝ W_L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedRing EndA] [NormedAlgebra ℝ EndA] [CompleteSpace EndA]
    [ChartedSpace E G] [LieGroup (Chart E) ∞ G] [IsKilling ℝ (Tangent E G)]
    (B K L : Subgroup G) [ChartedSpace E_B B] [LieGroup (Chart E_B) ∞ B]
    [ChartedSpace E_I ↥(B ⊓ L)] [LieGroup (Chart E_I) ∞ ↥(B ⊓ L)]
    [ChartedSpace E_L L] [LieGroup (Chart E_L) ∞ L]
    [HasCentralRadical ℝ (Tangent E_L L)]
    [Finite ↥(B ⊓ K)] (hsq : ∀ x : ↥(B ⊓ K), x ^ 2 = 1)
    (hB : ContMDiff (Chart E_B) (Chart E) ∞ B.subtype)
    (hI : ContMDiff (Chart E_I) (Chart E) ∞ (B ⊓ L).subtype)
    (hL : ContMDiff (Chart E_L) (Chart E) ∞ L.subtype)
    (ρ : G →* EndAˣ) (hρ : ContMDiff (Chart E) (Chart EndA) ∞ ρ)
    (hρi : Function.Injective ρ) (hρd : Function.Injective (homLieHom ρ hρ))
    (a : LieSubalgebra ℝ (Tangent E G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent E G)]
    (Δ : (rootSystem a).Base) (ν : a →ₗ[ℝ] ℂ)
    (hdom : ∀ α ∈ Δ.support, 0 ≤ (ν (coroot α.val)).im)
    (Y : a) (hY : ∀ α : a.root, α.val Y ≠ 0)
    (c : a ≃ₗ[ℝ] V) (ℓ : B →* Multiplicative V)
    (hℓ : ContMDiff (Chart E_B) (Chart V) ∞ (fun b ↦ (ℓ b).toAdd))
    (hBi : Function.Injective (homLieHom B.subtype hB))
    (hBr : (homLieHom B.subtype hB).toLinearMap.range =
      a.toSubmodule ⊔ ⨆ α : {α : a.root // 0 < α.val Y}, (rootSpace a α.val.val).toSubmodule)
    (hLi : Function.Injective (homLieHom L.subtype hL))
    (hLr : (homLieHom L.subtype hL).toLinearMap.range =
      (imaginaryParameterCentralizer a ν).toSubmodule)
    (hBLog : ∀ (x : Tangent E_B B) (hx : homLieHom B.subtype hB x ∈ a),
      mfderiv (Chart E_B) (Chart V) (fun b ↦ (ℓ b).toAdd) 1 x = c ⟨homLieHom B.subtype hB x, hx⟩)
    (θ : MulAut G) (hθ : ContMDiff (Chart E) (Chart E) ∞ θ)
    (hθa : ∀ x : a, homLieDifferential (I := Chart E) (J := Chart E) θ.toMonoidHom
      (x : Tangent E G) = -(x : Tangent E G))
    (pos : Multiplicative V →* G) (hposi : Function.Injective pos)
    (hpos : ∀ x : V, pos (Multiplicative.ofAdd x) =
      lieGroupExp (I := Chart E) (c.symm x : Tangent E G))
    (κ : Representation ℂ K ℂ)
    (hκ : ∀ x : (Subgroup.connectedComponentOfOne G).comap K.subtype, κ (x : K) = 1)
    {H F J W A : ι → Type}
    [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
    [∀ i, T2Space (H i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, CompleteSpace (F i)] [∀ i, FiniteDimensional ℝ (F i)]
    [∀ i, NormedAddCommGroup (J i)] [∀ i, NormedSpace ℝ (J i)] [∀ i, FiniteDimensional ℝ (J i)]
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)] [∀ i, FiniteDimensional ℝ (W i)]
    [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace ℝ (A i)] [∀ i, FiniteDimensional ℝ (A i)]
    [∀ i, ChartedSpace (F i) (H i)] [∀ i, LieGroup (Chart (F i)) ∞ (H i)]
    {I : ι → Type} (a_b : ∀ i, Module.Basis (I i) ℝ (A i))
    (j : (Σ i, I i) ≃ {α : Δ.support // (ν (coroot α.val.val)).im = 0})
    (d : ∀ i, A i →L[ℝ] V)
    (hd : ∀ i α, d i (a_b i α) = c (coroot (j ⟨i, α⟩).val.val.val))
    (g : ∀ i, H i →* L) (hg : ∀ i, ContMDiff (Chart (F i)) (Chart E_L) ∞ (g i))
    (hfin : ∀ i, Finite (g i).ker) (hgi : ∀ i, Function.Injective (homLieHom (g i) (hg i)))
    (index : ι ≃ {I : LieIdeal ℝ (derivedSeries ℝ (Tangent E_L L) 1) // IsAtom I})
    (hgr : ∀ i, (homLieHom (g i) (hg i)).toLinearMap.range =
      (index i).val.toSubmodule.map (derivedSeries ℝ (Tangent E_L L) 1).incl.toLinearMap)
    (a_H : ∀ i, LieSubalgebra ℝ (Tangent (F i) (H i))) [∀ i, (a_H i).IsCartanSubalgebra]
    (hga : ∀ i, a_H i ≤ (a.comap (homLieHom L.subtype hL)).comap (homLieHom (g i) (hg i))) :
    let Z := (imaginaryLeviCenterCartan a ν).map c.toLinearMap
    let νV := ν.comp c.symm.toLinearMap
    let ν_H i := νV.comp (d i).toLinearMap
    let f i := L.subtype.comp (g i)
    ∀ (B_H K_H : ∀ i, Subgroup (H i))
      (hBf : ∀ i, B_H i ≤ B.comap (f i)) (hKf : ∀ i, K_H i ≤ K.comap (f i)),
    let fB i : B_H i →* B := ((f i).subgroupComap B).comp (Subgroup.inclusion (hBf i))
    let fK i : K_H i →* K := ((f i).subgroupComap K).comp (Subgroup.inclusion (hKf i))
    ∀ [∀ i, ChartedSpace (J i) (B_H i)] [∀ i, LieGroup (Chart (J i)) ∞ (B_H i)]
      [∀ i, ChartedSpace (W i) (K_H i)] [∀ i, LieGroup (Chart (W i)) ∞ (K_H i)]
      [∀ i, CompactSpace (K_H i)] [∀ i, Finite ↥(B_H i ⊓ K_H i)],
    (∀ i (x : ↥(B_H i ⊓ K_H i)), x ^ 2 = 1) →
    (∀ i (x : H i), ∃ z : ↥(B_H i ⊓ K_H i), (z : H i) ∈ connectedComponent x) →
    ∀ (m : ∀ i, B_H i →* ↥(B_H i ⊓ K_H i))
      [∀ i, SimplyConnectedSpace (m i).ker] [∀ i, LocallyPathConnectedSpace (m i).ker],
    (∀ i, Continuous (m i)) →
    (∀ i (z : ↥(B_H i ⊓ K_H i)), m i (Subgroup.inclusion inf_le_left z) = z) →
    ∀ (ℓ_H : ∀ i, B_H i →* Multiplicative (A i)),
    (∀ i, ContMDiff (Chart (J i)) (Chart (A i)) ∞ (fun x ↦ (ℓ_H i x).toAdd)) →
    (∀ i (z : ↥(B_H i ⊓ K_H i)), ℓ_H i (Subgroup.inclusion inf_le_left z) = 1) →
    (∀ i (x : B_H i), (ℓ (fB i x)).toAdd = d i (ℓ_H i x).toAdd) →
    ∀ (b_H : ∀ i, H i → B_H i) (k_H : ∀ i, H i → K_H i),
    (∀ i, ContMDiff (Chart (F i)) (Chart (J i)) ∞ (b_H i)) →
    (∀ i, ContMDiff (Chart (F i)) (Chart (W i)) ∞ (k_H i)) →
    (∀ i (x : H i), (b_H i x : H i) * (k_H i x : H i) = x ∧ m i (b_H i x) = 1) →
    ∀ (roots : ∀ i, Finset (A i →ₗ[ℝ] ℝ)),
    let M i := mfderiv (Chart (J i)) (Chart (A i)) (fun x ↦ (ℓ_H i x).toAdd) 1
    (∀ i, Function.Surjective (M i)) →
    (∀ i (X : Tangent (J i) (B_H i)), (∑ α ∈ roots i, α) (M i X) =
      LinearMap.trace ℝ _ (LieAlgebra.ad ℝ (Tangent (J i) (B_H i)) X)) →
    let B₀ := B.comap L.subtype
    let K₀ := K.comap L.subtype
    let S := Subgroup.connectedComponentOfOne L
    let T i := Subgroup.connectedComponentOfOne (H i)
    let : ∀ i, LocallyConnectedSpace (H i) := fun i ↦ ChartedSpace.locallyConnectedSpace (F i) (H i)
    let : ∀ i, Fact (IsOpen (T i : Set (H i))) := fun _ ↦ ⟨isOpen_connectedComponent⟩
    let i_T (i : ι) : ContMDiff (Chart (F i)) (Chart (F i)) ∞ ((T i).subtype : T i → H i) :=
      contMDiff_subtype_val (U := ⟨(T i : Set (H i)), isOpen_connectedComponent⟩)
    let a_T (i : ι) := (a_H i).comap (homLieHom (T i).subtype (i_T i))
    (∀ i, Finite (Subgroup.center (T i))) →
    (∀ i, Subgroup.center (T i) ≤ (K_H i).comap (T i).subtype) →
    (∀ i, (B_H i).comap (T i).subtype ⊓ (K_H i).comap (T i).subtype =
      Subgroup.centralizer (exponentialSubgroup (M := Chart (F i)) (a_T i).toSubmodule : Set (T i)) ⊓
        (K_H i).comap (T i).subtype) →
    (B₀ ⊓ K₀ = Subgroup.centralizer
      (exponentialSubgroup (M := Chart E_L) (a.comap (homLieHom L.subtype hL)).toSubmodule :
        Set L) ⊓ K₀) →
    ∀ [ChartedSpace J_L B₀] [LieGroup (Chart J_L) ∞ B₀]
      [ChartedSpace W_L K₀] [LieGroup (Chart W_L) ∞ K₀] [CompactSpace K₀],
    (∀ l : L, ∃ b : B₀, ∃ x : S, (b : L) * (x : L) = l) →
    ∀ (m₀ : B₀ →* ↥(B₀ ⊓ K₀)) [SimplyConnectedSpace m₀.ker] [LocallyPathConnectedSpace m₀.ker],
    Continuous m₀ → (∀ z, m₀ (Subgroup.inclusion inf_le_left z) = z) →
    (∀ z : ↥(B₀ ⊓ K₀), ℓ (L.subtype.subgroupComap B (Subgroup.inclusion inf_le_left z)) = 1) →
    ∀ (b₀ : L → B₀) (k₀ : L → K₀),
    ContMDiff (Chart E_L) (Chart J_L) ∞ b₀ →
    ContMDiff (Chart E_L) (Chart W_L) ∞ k₀ →
    (∀ l, (b₀ l : L) * (k₀ l : L) = l) →
    ∀ (roots₀ : Finset (V →ₗ[ℝ] ℝ)),
    roots₀ = (Finset.univ.filter fun α : a.root ↦
      0 < α.val Y ∧ (ν (coroot α.val)).im = 0).image
        (fun α ↦ (α.val : a →ₗ[ℝ] ℝ).comp c.symm.toLinearMap) →
    let κ₀ := κ.comp (L.subtype.subgroupComap K)
    let δ₀ := κ₀.comp (Subgroup.inclusion (show B₀ ⊓ K₀ ≤ K₀ from inf_le_right))
    let μ i := κ.comp (fK i)
    let δ i := (μ i).comp (Subgroup.inclusion (show B_H i ⊓ K_H i ≤ K_H i from inf_le_right))
    let ℓ₀ := ℓ.comp (L.subtype.subgroupComap B)
    let P₀ := normalizedPrincipalSeries (Chart E_L) B₀ K₀ m₀ ℓ₀ δ₀ roots₀ νV
    let P i := normalizedPrincipalSeries (Chart (F i)) (B_H i) (K_H i) (m i) (ℓ_H i) (δ i) (roots i) (ν_H i)
    let : AddCommGroup P₀.toSubmodule := Submodule.addCommGroup (R := ℂ) P₀.toSubmodule
    let : ∀ i, AddCommGroup (P i).toSubmodule := fun i ↦ Submodule.addCommGroup (R := ℂ) (P i).toSubmodule
    (∃ e : (Z × (⨁ i, A i)) ≃ₗ[ℝ] V, ∀ z x,
      e (z, x) = (z : V) + DirectSum.toModule ℝ ι V (fun i ↦ (d i).toLinearMap) x) ∧
    (∀ i x, (ν_H i x).im = 0) ∧
    (IsUnitarizableDistinguishedConstituent (L := Tangent E_L L) P₀.toRepresentation
      (normalizedPrincipalSeriesLieAction (Chart E_L) B₀ K₀ m₀ ℓ₀ δ₀ roots₀ νV) κ₀ ↔
      (∀ x : Z, (νV (x : V)).re = 0) ∧
      ∀ i, IsUnitarizableDistinguishedConstituent (L := Tangent (F i) (H i)) (P i).toRepresentation
        (normalizedPrincipalSeriesLieAction (Chart (F i)) (B_H i) (K_H i)
          (m i) (ℓ_H i) (δ i) (roots i) (ν_H i)) (μ i)) := by
  classical
  intro Z νV ν_H f B_H K_H hBf hKf fB fK _ _ _ _ _ _ hsq_H hmeet m _ _ hm hret ℓ_H hℓ_H hℓM_H hlog_H
    b_H k_H hb_H hk_H hBK_H roots M hsurj htrace B₀ K₀ S T hLC hOpen i_T a_T hCentFin hCent hMF hM₀ _ _ _ _ _ hBS m₀ _ _ hm₀ hret₀ hℓM₀ b₀ k₀ hb₀ hk₀ hBK₀
    roots₀ hroots₀ κ₀ δ₀ μ δ ℓ₀ P₀ P add₀ addH
  let := add₀
  let := addH
  let := hLC
  let := hOpen
  have hdecomp := imaginaryLevi_cartan_equiv_of_simpleCoroots (decIndex := decIndex)
    a Δ ν hdom c a_b j (fun i ↦ (d i).toLinearMap) hd
  have hreal (i : ι) : ∀ x, (ν_H i x).im = 0 := by
    have hzero : Complex.imLm.comp (ν_H i) = 0 := by
      apply (a_b i).ext
      intro α
      change (ν (c.symm (d i (a_b i α)))).im = 0
      rw [hd, c.symm_apply_apply]
      exact (j ⟨i, α⟩).property
    exact fun x ↦ DFunLike.congr_fun hzero x
  have hf (i : ι) : Continuous (f i) := continuous_subtype_val.comp (hg i).continuous
  have hμ (i : ι) (x : (T i).comap (K_H i).subtype) : μ i (x : K_H i) = 1 := by
    let k := fK i (x : K_H i)
    have hx : (x : K_H i).val ∈ connectedComponent (1 : H i) := x.property
    have hk := (hf i).image_connectedComponent_subset (1 : H i) ⟨_, hx, rfl⟩
    rw [map_one] at hk
    exact hκ ⟨k, hk⟩
  let idG := MonoidHom.id G
  have hidG : ContMDiff (Chart E) (Chart E) ∞ idG := contMDiff_id
  have hidGd : Function.Injective (homLieDifferential (I := Chart E) (J := Chart E) idG) := by
    change Function.Injective (homLieDifferential (I := Chart E) (J := Chart E) (MonoidHom.id G))
    rw [homLieDifferential_id]
    exact Function.injective_id
  obtain ⟨_, htrace₀⟩ := originalLeviBorel_normalization_on_comap (ED := J_L)
    B L hB hL hI idG hidG hidGd ρ hρ hρd a Y hY ν c ℓ hℓ
    (by simpa only [idG, MonoidHom.id_comp] using hBr)
    (by simpa only [idG, MonoidHom.id_comp] using hLr)
    (by simpa only [idG, MonoidHom.id_comp] using hBLog)
  let qB := L.subtype.subgroupComap B
  have hqB : ContMDiff (Chart J_L) (Chart E_B) ∞ qB :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom qB
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  let aL := a.comap (homLieHom L.subtype hL)
  obtain ⟨hCartanL, _, _⟩ := exists_cartanEquiv_imaginaryParameterLevi a ν
    (homLieHom L.subtype hL) hLi hLr
  let : aL.IsCartanSubalgebra := hCartanL
  have hLab (x : Tangent E_L L) (hx : x ∈ aL) (y : Tangent E_L L) (hy : y ∈ aL) :
      ⁅x, y⁆ = 0 := by
    let dL := homLieHom L.subtype hL
    apply hLi
    change dL ⁅x, y⁆ = dL 0
    rw [dL.map_lie]
    exact (congrArg (fun z : a ↦ (z : Tangent E G))
      (trivial_lie_zero a a (⟨dL x, hx⟩ : a) (⟨dL y, hy⟩ : a))).trans dL.map_zero.symm
  let : CompleteSpace Z := FiniteDimensional.complete ℝ Z
  let : ConnectedSpace (Multiplicative Z) := inferInstanceAs (ConnectedSpace Z)
  let : IsTopologicalGroup (Multiplicative Z) := topologicalGroup_of_lieGroup (Chart Z) ∞
  let : IsAddTorsionFree Z := IsAddTorsionFree.of_isTorsionFree ℝ Z
  let : IsMulTorsionFree (Multiplicative Z) := inferInstanceAs (IsMulTorsionFree (Multiplicative Z))
  obtain ⟨zL, hzL, hzLi, hzLd, hzLr, hBZ, _, hlogZ, htraceZ⟩ :=
    exists_originalLevi_splitCentralCoordinate L B hL hB a c ν θ hθ hθa pos hposi hpos
      ℓ hℓ hLi hLr hBi (hBr.symm ▸ le_sup_left) hBLog
  let g_T (i : ι) := (g i).comp (T i).subtype
  have hg_T (i : ι) : ContMDiff (Chart (F i)) (Chart E_L) ∞ (g_T i) := (hg i).comp (i_T i)
  have hsub (i : ι) : Function.Bijective (homLieHom (T i).subtype (i_T i)) :=
    bijective_homLieDifferential_openSubgroup (Chart (F i)) (T i)
  have hgd (i : ι) : homLieHom (g_T i) (hg_T i) =
      (homLieHom (g i) (hg i)).comp (homLieHom (T i).subtype (i_T i)) :=
    homLieHom_comp (T i).subtype (g i) (i_T i) (hg i)
  have hdi_T (i : ι) : Function.Injective (homLieHom (g_T i) (hg_T i)) := by
    rw [hgd]
    exact (hgi i).comp (hsub i).injective
  have hgr_T (i : ι) : (homLieHom (g_T i) (hg_T i)).toLinearMap.range =
      (index i).val.toSubmodule.map (derivedSeries ℝ (Tangent E_L L) 1).incl.toLinearMap := by
    rw [hgd]
    change ((homLieHom (g i) (hg i)).toLinearMap.comp
      (homLieHom (T i).subtype (i_T i)).toLinearMap).range = _
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (hsub i).surjective), hgr]
  have hfin_T (i : ι) : Finite (g_T i).ker := by
    let := hfin i
    exact Finite.of_injective
      (fun x : (g_T i).ker ↦ (⟨((x : T i) : H i), x.property⟩ : (g i).ker))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun y : (g i).ker ↦ (y : H i)) h)))
  obtain ⟨p, hp, hcov, hpFin, hpCent, hpZ, hpF⟩ :=
    exists_linearLevi_connected_product_of_simpleIdeals (ρ.comp L.subtype) (hρ.comp hL)
      (hρi.comp L.subtype_injective) zL hzL hzLi hzLd (H := H) (E_H := F)
      index g_T hg_T hzLr hdi_T hgr_T hfin_T hCentFin
  let pZ := (S.subtype.comp p).comp (MonoidHom.inl (Multiplicative Z) (∀ i, T i))
  let pF i := ((S.subtype.comp p).comp (MonoidHom.inr (Multiplicative Z) (∀ i, T i))).comp
    (MonoidHom.mulSingle (fun k ↦ ↥(T k)) i)
  have hZeq : pZ = zL := MonoidHom.ext hpZ
  have hFeq (i : ι) : pF i = g_T i := MonoidHom.ext (hpF i)
  have hpZs : ContMDiff (Chart Z) (Chart E_L) ∞ pZ := hZeq.symm ▸ hzL
  have hpFs (i : ι) : ContMDiff (Chart (F i)) (Chart E_L) ∞ (pF i) := (hFeq i).symm ▸ hg_T i
  have hspan : (homLieHom pZ hpZs).toLinearMap.range ⊔
      (⨆ i, (a_T i).toSubmodule.map (homLieHom (pF i) (hpFs i)).toLinearMap) = aL.toSubmodule := by
    have ha_T (i : ι) := (cartanSubalgebra_openSubgroup_and_exponential_image (T i) (i_T i) (a_H i)).1
    let (i : ι) := ha_T i
    have ht := center_sup_iSup_map_factorCartans_eq_of_simpleIdeal_ranges
      index (fun i ↦ homLieHom (g_T i) (hg_T i)) hdi_T aL a_T hLab
      (Langlands.RootData.center_le_of_isCartanSubalgebra aL) (fun i x hx ↦ by
        rw [hgd]
        exact hga i hx) hgr_T
    have hZ : (homLieHom pZ hpZs).toLinearMap.range = (center ℝ (Tangent E_L L)).toSubmodule := by
      have hdZ : (homLieHom pZ hpZs).toLinearMap = (homLieHom zL hzL).toLinearMap := by
        ext x
        change mfderiv (Chart Z) (Chart E_L) pZ 1 x = mfderiv (Chart Z) (Chart E_L) zL 1 x
        rw [hZeq]
      rw [hdZ, hzLr]
    have hF (i : ι) : (homLieHom (pF i) (hpFs i)).toLinearMap =
        (homLieHom (g_T i) (hg_T i)).toLinearMap := by
      ext x
      change mfderiv (Chart (F i)) (Chart E_L) (pF i) 1 x =
        mfderiv (Chart (F i)) (Chart E_L) (g_T i) 1 x
      rw [hFeq]
    simpa only [hZ, hF] using ht
  let : Finite ↥(B₀ ⊓ K₀) := Finite.of_injective
    (fun x : ↥(B₀ ⊓ K₀) ↦ (⟨((x : L) : G), x.property⟩ : ↥(B ⊓ K)))
    (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun y : ↥(B ⊓ K) ↦ (y : G)) h)))
  let : DiscreteTopology ↥(B₀ ⊓ K₀) := Finite.instDiscreteTopology
  have hBz (z : Multiplicative Z) : (p (z, 1) : L) ∈ B₀ := by
    rw [hpZ]
    change z ∈ B.comap (L.subtype.comp zL)
    rw [hBZ]
    exact Subgroup.mem_top z
  have hBp (i : ι) (x : ((m i).ker.map (B_H i).subtype).comap (T i).subtype) :
      (p (1, Pi.mulSingle i (x : T i)) : L) ∈ B₀ := by
    rw [hpF]
    obtain ⟨b, _, hb⟩ := x.property
    change f i ((x : T i) : H i) ∈ B
    exact (congrArg (f i) hb) ▸ hBf i b.property
  have hKp (i : ι) (x : (K_H i).comap (T i).subtype) :
      (p (1, Pi.mulSingle i (x : T i)) : L) ∈ K₀ := by
    rw [hpF]
    exact hKf i x.property
  obtain ⟨hpB, hpK⟩ := originalLinearLevi_product_preimages_of_factor_cartans
    B₀ K₀ m₀ hm₀ hret₀ B_H K_H m b_H k_H hBK_H (ρ.comp L.subtype) (hρ.comp hL)
    (hρi.comp L.subtype_injective) aL.toSubmodule hLab hM₀
    (fun i ↦ (a_T i).toSubmodule) hMF hCent p hcov hp hpFin hpCent hBz hBp hKp hpZs hpFs hspan
  have hlog₀Z (z : Multiplicative Z) (y : B₀) (hy : (y : L) = (p (z, 1) : L)) :
      (ℓ₀ y).toAdd = (z.toAdd : V) :=
    have hz : z ∈ B.comap (L.subtype.comp zL) := hBZ.symm ▸ Subgroup.mem_top z
    have he : qB y = (L.subtype.comp zL).subgroupComap B ⟨z, hz⟩ :=
      Subtype.ext (congrArg (fun l : L ↦ (l : G)) (hy.trans (hpZ z)))
    (congrArg (fun b : B ↦ (ℓ b).toAdd) he).trans (hlogZ ⟨z, hz⟩)
  have hlog₀F (i : ι) (x : (B_H i).comap (T i).subtype) (y : B₀)
      (hy : (y : L) = (p (1, Pi.mulSingle i (x : T i)) : L)) :
      (ℓ₀ y).toAdd = d i (ℓ_H i ((T i).subtype.subgroupComap (B_H i) x)).toAdd := by
    let x' := (T i).subtype.subgroupComap (B_H i) x
    have he : qB y = fB i x' :=
      Subtype.ext (congrArg (fun l : L ↦ (l : G)) (hy.trans (hpF i x)))
    exact (congrArg (fun b : B ↦ (ℓ b).toAdd) he).trans (hlog_H i x')
  refine ⟨hdecomp, hreal, ?_⟩
  exact isUnitarizableDistinguishedConstituent_iff_linearLevi_splitCenter_and_full_factors
    B K L hsq κ hκ Z htraceZ B_H K_H hsq_H hmeet μ hμ m hm hret ℓ_H hℓ_H hℓM_H
    b_H k_H hb_H hk_H hBK_H roots d hsurj htrace p hp hcov hpB hpK hBS m₀ hm₀ hret₀
    ℓ₀ (hℓ.comp hqB) (MonoidHom.ext hℓM₀) hlog₀Z hlog₀F b₀ k₀ hb₀ hk₀ hBK₀ roots₀
    (by rw [hroots₀]; exact htrace₀) νV ν_H (fun _ ↦ rfl)

end Langlands.RealCoveringGroups
