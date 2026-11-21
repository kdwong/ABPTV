import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviBorelTrace
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPrincipalSeriesHaarDuality
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSubgroupLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviCompactFactorization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.IwasawaInclusionDifferentials
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactHaarMeasure

/-! # Haar pairing on the original Levi principal series -/

noncomputable section

open LieAlgebra LieModule MeasureTheory Representation Topology
open scoped Manifold ContDiff TensorProduct ComplexConjugate Classical

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local notation "Chart" E:arg => 𝓘(ℝ, E)

local instance leviHaarTangentFiniteDimensional {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group U] [TopologicalSpace U] [ChartedSpace E U] :
    FiniteDimensional ℝ (GroupLieAlgebra (Chart E) U) :=
  inferInstanceAs (FiniteDimensional ℝ E)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4700000 in
/-- The normalized principal series of the original Levi at negative
conjugate parameters are paired by the compact Haar integral, for the
specified ambient subgroup structures and Cartan identities. The common
compact realization and its transported actions satisfy the same mixed
identity.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem exists_originalLevi_normalizedPrincipalSeries_mixed_haar_and_compact_actions
    {EG EF EB EL EK ED EC G F A R M V : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] [CompleteSpace EG]
    [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF] [CompleteSpace EF]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [CompleteSpace EL]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [NormedAddCommGroup ED] [NormedSpace ℝ ED] [FiniteDimensional ℝ ED] [CompleteSpace ED]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC] [CompleteSpace EC]
    [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G]
    [Group F] [TopologicalSpace F] [ChartedSpace EF F] [LieGroup (Chart EF) ∞ F]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [IsKilling ℝ (GroupLieAlgebra (Chart EF) F)]
    [Group M] [TopologicalSpace M] [DiscreteTopology M]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (B P L K : Subgroup G) [CompactSpace K]
    [ChartedSpace EB B] [LieGroup (Chart EB) ∞ B]
    [ChartedSpace EL L] [LieGroup (Chart EL) ∞ L]
    [ChartedSpace EK K] [LieGroup (Chart EK) ∞ K]
    [ChartedSpace ED ↥(B ⊓ L)] [LieGroup (Chart ED) ∞ ↥(B ⊓ L)]
    [ChartedSpace EC ↥(K ⊓ L)] [LieGroup (Chart EC) ∞ ↥(K ⊓ L)]
    (hBP : B ≤ P) (hLP : L ≤ P) (hPK : P ⊓ K ≤ L)
    (hLc : IsClosed (L : Set G))
    (hB : ContMDiff (Chart EB) (Chart EG) ∞ B.subtype)
    (hL : ContMDiff (Chart EL) (Chart EG) ∞ L.subtype)
    (hK : ContMDiff (Chart EK) (Chart EG) ∞ K.subtype)
    (hD : ContMDiff (Chart ED) (Chart EG) ∞ (B ⊓ L).subtype)
    (hDi : ∀ x : ↥(B ⊓ L), Function.Injective
      (mfderiv (Chart ED) (Chart EG) (B ⊓ L).subtype x))
    (hC : ContMDiff (Chart EC) (Chart EG) ∞ (K ⊓ L).subtype)
    (hCi : ∀ x : ↥(K ⊓ L), Function.Injective
      (mfderiv (Chart EC) (Chart EG) (K ⊓ L).subtype x))
    (b : G → B) (k : G → K) (hb : ContMDiff (Chart EG) (Chart EB) ∞ b)
    (hk : ContMDiff (Chart EG) (Chart EK) ∞ k) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (π : G →* F) (hπ : ContMDiff (Chart EG) (Chart EF) ∞ π)
    (hπi : Function.Injective (LieGroups.homLieDifferential (I := Chart EG) (J := Chart EF) π))
    (r : F →* Rˣ) (hr : ContMDiff (Chart EF) (Chart R) ∞ r)
    (hri : Function.Injective (LieGroups.homLieDifferential (I := Chart EF) (J := Chart R) r))
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart EF) F))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra (Chart EF) F)]
    (H : a) (hH : ∀ α : a.root, α.1 H ≠ 0)
    (c : a ≃ₗ[ℝ] A) (ν : A →ₗ[ℝ] ℂ)
    (θ : GroupLieAlgebra (Chart EF) F ≃ₗ⁅ℝ⁆ GroupLieAlgebra (Chart EF) F)
    (hθ : IsCartanInvolution θ) (hθa : ∀ X : a, θ (X : GroupLieAlgebra (Chart EF) F) = -X)
    (hfix : ∀ X : GroupLieAlgebra (Chart EK) K,
      θ (LieGroups.homLieHom (π.comp K.subtype) (hπ.comp hK) X) =
        LieGroups.homLieHom (π.comp K.subtype) (hπ.comp hK) X)
    (m : B →* M) (hm : Continuous m) (logA : B →* Multiplicative A)
    (hlog : ContMDiff (Chart EB) (Chart A) ∞ (fun b : B ↦ (logA b).toAdd))
    (δ : Representation ℂ M V) (κ : Representation ℂ K V)
    (hlogM : logA.comp (K.subtype.subgroupComap B) = 1)
    (hres : δ.comp (m.comp (K.subtype.subgroupComap B)) = κ.comp (B.comap K.subtype).subtype)
    (hBimage : (LieGroups.homLieHom (π.comp B.subtype) (hπ.comp hB)).toLinearMap.range =
      a.toSubmodule ⊔ ⨆ α : {α : a.root // 0 < α.1 H}, (rootSpace a α.1.1).toSubmodule)
    (hLimage : (LieGroups.homLieHom (π.comp L.subtype) (hπ.comp hL)).toLinearMap.range =
      (imaginaryParameterCentralizer a (ν.comp c.toLinearMap)).toSubmodule)
    (hCartan : ∀ (Y : GroupLieAlgebra (Chart EB) B)
      (hY : LieGroups.homLieHom (π.comp B.subtype) (hπ.comp hB) Y ∈ a),
      mfderiv (Chart EB) (Chart A) (fun b : B ↦ (logA b).toAdd) 1 Y =
        c ⟨LieGroups.homLieHom (π.comp B.subtype) (hπ.comp hB) Y, hY⟩)
    (bV : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hbV : bV.IsSymm) :
    let D := B.comap L.subtype
    let C := K.comap L.subtype
    let mD := m.comp (L.subtype.subgroupComap B)
    let logD := logA.comp (L.subtype.subgroupComap B)
    let roots := (Finset.univ.filter (fun α : a.root ↦
      0 < α.1 H ∧ ((ν.comp c.toLinearMap) (IsKilling.coroot α.1)).im = 0)).image
      (fun α ↦ (Weight.toLinear ℝ a (GroupLieAlgebra (Chart EF) F) α.1).comp c.symm.toLinearMap)
    ∃ cD : ChartedSpace ED D, let := cD
      ∃ _ : LieGroup (Chart ED) ∞ D,
        ∃ cC : ChartedSpace EC C, let := cC
          ∃ _ : LieGroup (Chart EC) ∞ C,
            ∃ _ : CompactSpace C,
              let : MeasurableSpace C := borel C
              let : BorelSpace C := ⟨rfl⟩
              let μ : Measure C := Measure.haar
              let ν' := -(Complex.conjAe.toLinearEquiv.toLinearMap.comp ν)
              let I η := normalizedPrincipalSeries (Chart EL) D C mD logD δ roots η
              let d η := normalizedPrincipalSeriesLieAction (Chart EL) D C mD logD δ roots η
              let i := (D.comap C.subtype).subtype
              let σ := (κ.comp (L.subtype.subgroupComap K)).comp i
              let : Module ℝ (coindV i σ) := Module.restrictScalars ℝ ℂ (coindV i σ)
              let : IsScalarTower ℝ ℂ (coindV i σ) := by
                constructor
                intro x z v
                apply Subtype.ext
                funext u
                change (x • z) • v.val u = x • (z • v.val u)
                exact smul_assoc x z (v.val u)
              let T := smoothLocallyFinitePart (Chart EC) (coind i σ)
              let : AddCommGroup T.toSubmodule :=
                Submodule.addCommGroup (R := ℂ) (M := coindV i σ) T.toSubmodule
              ∃ (e : ∀ η, Representation.Equiv T.toRepresentation (I η).toRepresentation)
                (F : (A →ₗ[ℝ] ℂ) →
                  (ℂ ⊗[ℝ] GroupLieAlgebra (Chart EL) L) →ₗ⁅ℂ⁆ Module.End ℂ T.toSubmodule),
                (∀ η f (u : C), (e η f).val.val (u : L) = f.val.val u) ∧
                (∀ η X f, e η (F η X f) = d η X (e η f)) ∧
                (∀ (X : GroupLieAlgebra (Chart EL) L) (v w : T.toSubmodule),
                  (∫ u : C, bV ((F ν (1 ⊗ₜ[ℝ] X) v).val.val u) (w.val.val u) ∂μ) +
                    (∫ u : C, bV (v.val.val u) ((F ν' (1 ⊗ₜ[ℝ] X) w).val.val u) ∂μ) = 0) ∧
                ∃ Q : (I ν).toSubmodule →ₗ⋆[ℂ] (I ν').toSubmodule →ₗ[ℂ] ℂ,
                  (∀ v w, Q v w = ∫ u : C, bV (v.val.val (u : L)) (w.val.val (u : L)) ∂μ) ∧
                  (∀ u v w, Q ((I ν).toRepresentation u v) ((I ν').toRepresentation u w) = Q v w) ∧
                  ∀ (X : GroupLieAlgebra (Chart EL) L) v w,
                    Q (d ν (1 ⊗ₜ[ℝ] X) v) w + Q v (d ν' (1 ⊗ₜ[ℝ] X) w) = 0 := by
  intro D C mD logD roots
  obtain ⟨cD, lD, eD, heD, heDs, heDis, hDL⟩ := exists_lieGroup_comap_subtype_of_inf (ED := ED) (EL := EL) B L
  let := cD
  let := lD
  obtain ⟨cC, lC, eC, heC, heCs, heCis, hCL⟩ := exists_lieGroup_comap_subtype_of_inf (ED := EC) (EL := EL) K L
  let := cC
  let := lC
  have hcompact : CompactSpace C := by
    have hKc : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
    apply isCompact_iff_compactSpace.mp
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    have heq : L.subtype '' (C : Set L) = (K : Set G) ∩ (L : Set G) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hy, y.property⟩
      · rintro ⟨hx, hxL⟩
        exact ⟨⟨x, hxL⟩, hx, rfl⟩
    change IsCompact (L.subtype '' (C : Set L))
    rw [heq]
    exact hKc.inter_right hLc
  refine ⟨cD, lD, cC, lC, hcompact, ?_⟩
  let := hcompact
  let : MeasurableSpace C := borel C
  let : BorelSpace C := ⟨rfl⟩
  let μ : Measure C := Measure.haar
  let : SecondCountableTopology L := inferInstanceAs (SecondCountableTopology (L : Set G))
  let : SecondCountableTopology C := inferInstanceAs (SecondCountableTopology (C : Set L))
  let : μ.IsMulRightInvariant := isMulRightInvariant_haar_of_compact
  let qD := L.subtype.subgroupComap B
  let qC := L.subtype.subgroupComap K
  have hqD : ContMDiff (Chart ED) (Chart EB) ∞ qD :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom qD
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  have hqC : ContMDiff (Chart EC) (Chart EK) ∞ qC :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom qC
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  have hfixC (X : GroupLieAlgebra (Chart EC) C) :
      θ (LieGroups.homLieHom (π.comp (L.subtype.comp C.subtype)) (hπ.comp (hL.comp hCL)) X) =
        LieGroups.homLieHom (π.comp (L.subtype.comp C.subtype)) (hπ.comp (hL.comp hCL)) X := by
    change θ (LieGroups.homLieDifferential (I := Chart EC) (J := Chart EF)
      ((π.comp K.subtype).comp qC) X) =
        LieGroups.homLieDifferential (I := Chart EC) (J := Chart EF) ((π.comp K.subtype).comp qC) X
    rw [LieGroups.homLieDifferential_comp qC (π.comp K.subtype) hqC (hπ.comp hK)]
    exact hfix _
  obtain ⟨ht, β, hβs, hβp, hβi⟩ := originalLevi_adjoint_trace_and_compact_invariant_form
    L C hL hCL π hπ hπi a (ν.comp c.toLinearMap) θ hθ hθa hLimage hfixC
  let q := Subgroup.inclusion (show B ⊓ L ≤ B from inf_le_left)
  let e := LieGroups.equivLieEquiv eD heDs heDis
  have hq : qD = q.comp eD.toMonoidHom := by
    ext x
    exact (heD x).symm
  have htrace (Y : GroupLieAlgebra (Chart ED) D) :
      (∑ α ∈ roots, α) (mfderiv (Chart ED) (Chart A) (fun y : D ↦ (logD y).toAdd) 1 Y) =
        LinearMap.trace ℝ (GroupLieAlgebra (Chart ED) D) (LieAlgebra.ad ℝ _ Y) := by
    have hh := originalLeviBorel_restricted_logarithmic_root_sum_eq_trace_ad B L hB hL hD
      π hπ hπi r hr hri a H hH (ν.comp c.toLinearMap) c logA hlog hBimage hLimage hCartan (e Y)
    dsimp only at hh
    have hqsm : ContMDiff (Chart ED) (Chart EB) ∞ q :=
      TauCeti.Lie.contMDiff_of_continuous_monoidHom q (continuous_subtype_val.subtype_mk _)
    have hlogq := hlog.comp hqsm
    have he := mfderiv_comp_apply_of_eq (1 : D)
      (hlogq.mdifferentiableAt (by simp)) (heDs.mdifferentiableAt (by simp)) eD.map_one Y
    change mfderiv (Chart ED) (Chart A) (fun y : D ↦ ((logA.comp (q.comp eD.toMonoidHom)) y).toAdd) 1 Y =
      mfderiv (Chart ED) (Chart A) (fun y : ↥(B ⊓ L) ↦ ((logA.comp q) y).toAdd) 1 (e Y) at he
    rw [← hq] at he
    rw [show logD = logA.comp qD from rfl, he]
    rw [← LinearMap.trace_conj' (LieAlgebra.ad ℝ _ Y) e.toLinearEquiv, LieAlgebra.conj_ad_apply]
    exact hh
  let u : (D.comap C.subtype) →* B.comap K.subtype :=
    (qC.comp (D.comap C.subtype).subtype).codRestrict _ (fun n ↦ n.property)
  have hlogDM : logD.comp (C.subtype.subgroupComap D) = 1 := by
    ext n
    exact DFunLike.congr_fun hlogM (u n)
  have hresD : δ.comp (mD.comp (C.subtype.subgroupComap D)) =
      (κ.comp qC).comp (D.comap C.subtype).subtype := by
    ext n v
    exact DFunLike.congr_fun (DFunLike.congr_fun hres (u n)) v
  have hFactors (J : Subgroup G) (hJ : J = L ⊓ K) [ChartedSpace EC J]
      (hJsm : ContMDiff (Chart EC) (Chart EG) ∞ J.subtype)
      (hJi : ∀ x : J, Function.Injective (mfderiv (Chart EC) (Chart EG) J.subtype x)) :
      ∃ (b₀ : L → ↥(B ⊓ L)) (k₀ : L → J),
        ContMDiff (Chart EL) (Chart ED) ∞ b₀ ∧ ContMDiff (Chart EL) (Chart EC) ∞ k₀ ∧
        ∀ l : L, (b₀ l : G) * (k₀ l : G) = l := by
    subst J
    obtain ⟨b₀, k₀, hb₀, hk₀, _, _, hprod₀⟩ :=
      exists_smooth_leviBorelCompactFactors_of_injective_mfderiv B P L K hBP hLP hPK
        hL hD hDi hJsm hJi (fun g ↦ (b g : G)) (fun g ↦ (k g : G))
        (fun g ↦ (b g).property) (fun g ↦ (k g).property) (hB.comp hb) (hK.comp hk) hBK
    exact ⟨b₀, k₀, hb₀, hk₀, hprod₀⟩
  obtain ⟨b₀, k₀, hb₀, hk₀, hprod₀⟩ := hFactors (K ⊓ L) (inf_comm K L) hC hCi
  let bL := eD.symm ∘ b₀
  let kL := eC.symm ∘ k₀
  have hprod (l : L) : (bL l : L) * (kL l : L) = l := by
    apply Subtype.ext
    change ((bL l : L) : G) * ((kL l : L) : G) = l
    rw [← heD (bL l), ← heC (kL l)]
    simpa only [bL, kL, Function.comp_apply, MulEquiv.apply_symm_apply] using hprod₀ l
  have hbL := heDis.comp hb₀
  have hkL := heCis.comp hk₀
  have hspan :
      (LieGroups.homLieDifferential (I := Chart ED) (J := Chart EL) D.subtype).toLinearMap.range ⊔
      (LieGroups.homLieDifferential (I := Chart EC) (J := Chart EL) C.subtype).toLinearMap.range = ⊤ := by
    rw [← LinearMap.range_coprod, LinearMap.range_eq_top]
    exact surjective_tangent_sum_of_smooth_product_factors D C hDL hCL bL kL hprod hbL hkL
  let : Finite D.subtype.ker := by rw [Subgroup.ker_subtype]; infer_instance
  let : Finite C.subtype.ker := by rw [Subgroup.ker_subtype]; infer_instance
  let : Finite L.subtype.ker := by rw [Subgroup.ker_subtype]; infer_instance
  let rL := r.comp (π.comp L.subtype)
  have hrL := hr.comp (hπ.comp hL)
  have hriL : Function.Injective (LieGroups.homLieDifferential (I := Chart EL) (J := Chart R) rL) := by
    rw [LieGroups.homLieDifferential_comp (π.comp L.subtype) r (hπ.comp hL) hr,
      LieGroups.homLieDifferential_comp L.subtype π hL hπ]
    exact hri.comp (hπi.comp (injective_mfderiv_of_finite_ker L.subtype hL))
  intro _ _ _ ν' I d i σ _ _ T _
  have hActions := exists_common_compact_normalizedPrincipalSeries_actions
    D C hCL mD logD (hm.comp hqD.continuous) (hlog.comp hqD) δ (κ.comp qC)
    hlogDM hresD bL kL hprod hbL hkL roots
  choose e F he hF hCov hCompact using hActions
  obtain ⟨Q, hQ, hQK, hQL⟩ := exists_original_normalizedPrincipalSeries_mixed_haar D C hDL hCL
    (injective_mfderiv_of_finite_ker D.subtype hDL) (injective_mfderiv_of_finite_ker C.subtype hCL)
    hspan ht β hβs hβp hβi rL hrL hriL mD logD (hm.comp hqD.continuous)
    (hlog.comp hqD) δ (κ.comp qC) hlogDM hresD bL kL hprod hbL hkL roots htrace μ bV hbV ν
  refine ⟨e, F, he, hF, ?_, Q, hQ, hQK, hQL⟩
  intro X v w
  have h := hQL X (e ν v) (e ν' w)
  have h₁ := hF ν (1 ⊗ₜ[ℝ] X) v
  have h₂ := hF ν' (1 ⊗ₜ[ℝ] X) w
  rw [← h₁, ← h₂, hQ, hQ] at h
  simpa only [he] using h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
/-- The normalized principal series of the original Levi at negative
conjugate parameters are paired by the compact Haar integral, for the
specified ambient subgroup structures and Cartan identities.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem exists_originalLevi_normalizedPrincipalSeries_mixed_haar
    {EG EF EB EL EK ED EC G F A R M V : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] [CompleteSpace EG]
    [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF] [CompleteSpace EF]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [CompleteSpace EL]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [NormedAddCommGroup ED] [NormedSpace ℝ ED] [FiniteDimensional ℝ ED] [CompleteSpace ED]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC] [CompleteSpace EC]
    [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G]
    [Group F] [TopologicalSpace F] [ChartedSpace EF F] [LieGroup (Chart EF) ∞ F]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [IsKilling ℝ (GroupLieAlgebra (Chart EF) F)]
    [Group M] [TopologicalSpace M] [DiscreteTopology M]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (B P L K : Subgroup G) [CompactSpace K]
    [ChartedSpace EB B] [LieGroup (Chart EB) ∞ B]
    [ChartedSpace EL L] [LieGroup (Chart EL) ∞ L]
    [ChartedSpace EK K] [LieGroup (Chart EK) ∞ K]
    [ChartedSpace ED ↥(B ⊓ L)] [LieGroup (Chart ED) ∞ ↥(B ⊓ L)]
    [ChartedSpace EC ↥(K ⊓ L)] [LieGroup (Chart EC) ∞ ↥(K ⊓ L)]
    (hBP : B ≤ P) (hLP : L ≤ P) (hPK : P ⊓ K ≤ L)
    (hLc : IsClosed (L : Set G))
    (hB : ContMDiff (Chart EB) (Chart EG) ∞ B.subtype)
    (hL : ContMDiff (Chart EL) (Chart EG) ∞ L.subtype)
    (hK : ContMDiff (Chart EK) (Chart EG) ∞ K.subtype)
    (hD : ContMDiff (Chart ED) (Chart EG) ∞ (B ⊓ L).subtype)
    (hDi : ∀ x : ↥(B ⊓ L), Function.Injective
      (mfderiv (Chart ED) (Chart EG) (B ⊓ L).subtype x))
    (hC : ContMDiff (Chart EC) (Chart EG) ∞ (K ⊓ L).subtype)
    (hCi : ∀ x : ↥(K ⊓ L), Function.Injective
      (mfderiv (Chart EC) (Chart EG) (K ⊓ L).subtype x))
    (b : G → B) (k : G → K) (hb : ContMDiff (Chart EG) (Chart EB) ∞ b)
    (hk : ContMDiff (Chart EG) (Chart EK) ∞ k) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (π : G →* F) (hπ : ContMDiff (Chart EG) (Chart EF) ∞ π)
    (hπi : Function.Injective (LieGroups.homLieDifferential (I := Chart EG) (J := Chart EF) π))
    (r : F →* Rˣ) (hr : ContMDiff (Chart EF) (Chart R) ∞ r)
    (hri : Function.Injective (LieGroups.homLieDifferential (I := Chart EF) (J := Chart R) r))
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart EF) F))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra (Chart EF) F)]
    (H : a) (hH : ∀ α : a.root, α.1 H ≠ 0)
    (c : a ≃ₗ[ℝ] A) (ν : A →ₗ[ℝ] ℂ)
    (θ : GroupLieAlgebra (Chart EF) F ≃ₗ⁅ℝ⁆ GroupLieAlgebra (Chart EF) F)
    (hθ : IsCartanInvolution θ) (hθa : ∀ X : a, θ (X : GroupLieAlgebra (Chart EF) F) = -X)
    (hfix : ∀ X : GroupLieAlgebra (Chart EK) K,
      θ (LieGroups.homLieHom (π.comp K.subtype) (hπ.comp hK) X) =
        LieGroups.homLieHom (π.comp K.subtype) (hπ.comp hK) X)
    (m : B →* M) (hm : Continuous m) (logA : B →* Multiplicative A)
    (hlog : ContMDiff (Chart EB) (Chart A) ∞ (fun b : B ↦ (logA b).toAdd))
    (δ : Representation ℂ M V) (κ : Representation ℂ K V)
    (hlogM : logA.comp (K.subtype.subgroupComap B) = 1)
    (hres : δ.comp (m.comp (K.subtype.subgroupComap B)) = κ.comp (B.comap K.subtype).subtype)
    (hBimage : (LieGroups.homLieHom (π.comp B.subtype) (hπ.comp hB)).toLinearMap.range =
      a.toSubmodule ⊔ ⨆ α : {α : a.root // 0 < α.1 H}, (rootSpace a α.1.1).toSubmodule)
    (hLimage : (LieGroups.homLieHom (π.comp L.subtype) (hπ.comp hL)).toLinearMap.range =
      (imaginaryParameterCentralizer a (ν.comp c.toLinearMap)).toSubmodule)
    (hCartan : ∀ (Y : GroupLieAlgebra (Chart EB) B)
      (hY : LieGroups.homLieHom (π.comp B.subtype) (hπ.comp hB) Y ∈ a),
      mfderiv (Chart EB) (Chart A) (fun b : B ↦ (logA b).toAdd) 1 Y =
        c ⟨LieGroups.homLieHom (π.comp B.subtype) (hπ.comp hB) Y, hY⟩)
    (bV : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hbV : bV.IsSymm) :
    let D := B.comap L.subtype
    let C := K.comap L.subtype
    let mD := m.comp (L.subtype.subgroupComap B)
    let logD := logA.comp (L.subtype.subgroupComap B)
    let roots := (Finset.univ.filter (fun α : a.root ↦
      0 < α.1 H ∧ ((ν.comp c.toLinearMap) (IsKilling.coroot α.1)).im = 0)).image
      (fun α ↦ (Weight.toLinear ℝ a (GroupLieAlgebra (Chart EF) F) α.1).comp c.symm.toLinearMap)
    ∃ cD : ChartedSpace ED D, let := cD
      ∃ _ : LieGroup (Chart ED) ∞ D,
        ∃ cC : ChartedSpace EC C, let := cC
          ∃ _ : LieGroup (Chart EC) ∞ C,
            ∃ _ : CompactSpace C,
              let : MeasurableSpace C := borel C
              let : BorelSpace C := ⟨rfl⟩
              let μ : Measure C := Measure.haar
              let ν' := -(Complex.conjAe.toLinearEquiv.toLinearMap.comp ν)
              let I η := normalizedPrincipalSeries (Chart EL) D C mD logD δ roots η
              let d η := normalizedPrincipalSeriesLieAction (Chart EL) D C mD logD δ roots η
              ∃ Q : (I ν).toSubmodule →ₗ⋆[ℂ] (I ν').toSubmodule →ₗ[ℂ] ℂ,
                (∀ v w, Q v w = ∫ u : C, bV (v.val.val (u : L)) (w.val.val (u : L)) ∂μ) ∧
                (∀ u v w, Q ((I ν).toRepresentation u v) ((I ν').toRepresentation u w) = Q v w) ∧
                ∀ (X : GroupLieAlgebra (Chart EL) L) v w,
                  Q (d ν (1 ⊗ₜ[ℝ] X) v) w + Q v (d ν' (1 ⊗ₜ[ℝ] X) w) = 0 := by
  intro D C mD logD roots
  obtain ⟨cD, lD, cC, lC, hcompact, _, _, _, _, _, Q, hQ, hQK, hQL⟩ :=
    exists_originalLevi_normalizedPrincipalSeries_mixed_haar_and_compact_actions
      B P L K hBP hLP hPK hLc hB hL hK hD hDi hC hCi b k hb hk hBK π hπ hπi r hr hri
      a H hH c ν θ hθ hθa hfix m hm logA hlog δ κ hlogM hres hBimage hLimage hCartan bV hbV
  exact ⟨cD, lD, cC, lC, hcompact, Q, hQ, hQK, hQL⟩

end Langlands.RealCoveringGroups

