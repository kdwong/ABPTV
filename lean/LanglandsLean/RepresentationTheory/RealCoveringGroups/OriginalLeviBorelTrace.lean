import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactOrthogonalSplit
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalNormalizedInducingDuality
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactTangentGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryLeviCartan

/-! # Normalization on the original Borel–Levi intersection -/

noncomputable section

open LieAlgebra LieModule
open scoped Manifold ContDiff Classical

namespace Langlands.RealCoveringGroups

local notation "Chart" E:arg => 𝓘(ℝ, E)

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance tangentFiniteDimensional {E Q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group Q] [TopologicalSpace Q] [ChartedSpace E Q] :
    FiniteDimensional ℝ (GroupLieAlgebra (Chart E) Q) :=
  inferInstanceAs (FiniteDimensional ℝ E)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- On the original Borel–Levi intersection the restricted logarithm and
the positive roots of the Levi give the adjoint trace. An injective
ambient differential allows either the original linear group or its cover.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem originalLeviBorel_restricted_logarithmic_root_sum_eq_trace_ad
    {EG EF EB EL ED G F A R : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] [CompleteSpace EG]
    [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF] [CompleteSpace EF]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL]
    [NormedAddCommGroup ED] [NormedSpace ℝ ED] [FiniteDimensional ℝ ED] [CompleteSpace ED]
    [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G]
    [Group F] [TopologicalSpace F] [ChartedSpace EF F] [LieGroup (Chart EF) ∞ F]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [IsKilling ℝ (GroupLieAlgebra (Chart EF) F)]
    (B L : Subgroup G)
    [ChartedSpace EB B] [LieGroup (Chart EB) ∞ B]
    [ChartedSpace EL L] [LieGroup (Chart EL) ∞ L]
    [ChartedSpace ED ↥(B ⊓ L)] [LieGroup (Chart ED) ∞ ↥(B ⊓ L)]
    (hB : ContMDiff (Chart EB) (Chart EG) ∞ B.subtype)
    (hL : ContMDiff (Chart EL) (Chart EG) ∞ L.subtype)
    (hD : ContMDiff (Chart ED) (Chart EG) ∞ (B ⊓ L).subtype)
    (π : G →* F) (hπ : ContMDiff (Chart EG) (Chart EF) ∞ π)
    (hπi : Function.Injective (LieGroups.homLieDifferential (I := Chart EG) (J := Chart EF) π))
    (r : F →* Rˣ) (hr : ContMDiff (Chart EF) (Chart R) ∞ r)
    (hri : Function.Injective (LieGroups.homLieDifferential (I := Chart EF) (J := Chart R) r))
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart EF) F))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra (Chart EF) F)]
    (H : a) (hH : ∀ α : a.root, α.1 H ≠ 0) (ν : a →ₗ[ℝ] ℂ)
    (c : a ≃ₗ[ℝ] A) (logA : B →* Multiplicative A)
    (hlog : ContMDiff (Chart EB) (Chart A) ∞ (fun b : B ↦ (logA b).toAdd))
    (hBimage : (LieGroups.homLieHom (π.comp B.subtype) (hπ.comp hB)).toLinearMap.range =
      a.toSubmodule ⊔ ⨆ α : {α : a.root // 0 < α.1 H}, (rootSpace a α.1.1).toSubmodule)
    (hLimage : (LieGroups.homLieHom (π.comp L.subtype) (hπ.comp hL)).toLinearMap.range =
      (imaginaryParameterCentralizer a ν).toSubmodule)
    (hCartan : ∀ (Y : GroupLieAlgebra (Chart EB) B)
      (hY : LieGroups.homLieHom (π.comp B.subtype) (hπ.comp hB) Y ∈ a),
      mfderiv (Chart EB) (Chart A) (fun b : B ↦ (logA b).toAdd) 1 Y =
        c ⟨LieGroups.homLieHom (π.comp B.subtype) (hπ.comp hB) Y, hY⟩)
    (X : GroupLieAlgebra (Chart ED) ↥(B ⊓ L)) :
    let q := Subgroup.inclusion (show B ⊓ L ≤ B from inf_le_left)
    let S := Finset.univ.filter (fun α : a.root ↦ 0 < α.1 H ∧ (ν (IsKilling.coroot α.1)).im = 0)
    let roots := S.image (fun α ↦ (Weight.toLinear ℝ a (GroupLieAlgebra (Chart EF) F) α.1).comp
      c.symm.toLinearMap)
    (∑ α ∈ roots, α) (mfderiv (Chart ED) (Chart A) (fun x ↦ ((logA.comp q) x).toAdd) 1 X) =
      LinearMap.trace ℝ (GroupLieAlgebra (Chart ED) ↥(B ⊓ L)) (LieAlgebra.ad ℝ _ X) := by
  intro q S roots
  let D := B ⊓ L
  let j := π.comp D.subtype
  have hj : ContMDiff (Chart ED) (Chart EF) ∞ j := hπ.comp hD
  have hq : ContMDiff (Chart ED) (Chart EB) ∞ q :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom q (continuous_subtype_val.subtype_mk _)
  have hlogD : ContMDiff (Chart ED) (Chart A) ∞ (fun x ↦ ((logA.comp q) x).toAdd) :=
    hlog.comp hq
  let d := LieGroups.homLieHom j hj
  let dB := LieGroups.homLieHom (π.comp B.subtype) (hπ.comp hB)
  let dL := LieGroups.homLieHom (π.comp L.subtype) (hπ.comp hL)
  let dp := LieGroups.homLieDifferential (I := Chart EG) (J := Chart EF) π
  have hd : LieGroups.homLieDifferential (I := Chart ED) (J := Chart EF) j =
      dp.comp (LieGroups.homLieDifferential (I := Chart ED) (J := Chart EG) D.subtype) :=
    LieGroups.homLieDifferential_comp D.subtype π hD hπ
  let : Finite D.subtype.ker := by rw [Subgroup.ker_subtype]; infer_instance
  have hdi : Function.Injective (LieGroups.homLieDifferential (I := Chart ED) (J := Chart EF) j) := by
    rw [hd]
    exact hπi.comp (injective_mfderiv_of_finite_ker D.subtype hD)
  have hDB (Y : GroupLieAlgebra (Chart ED) D) :
      d Y = dB (LieGroups.homLieDifferential (I := Chart ED) (J := Chart EB) q Y) :=
    DFunLike.congr_fun (LieGroups.homLieDifferential_comp q (π.comp B.subtype) hq (hπ.comp hB)) Y
  have hCartanD (Y : GroupLieAlgebra (Chart ED) D) (hY : d Y ∈ a) :
      mfderiv (Chart ED) (Chart A) (fun x ↦ ((logA.comp q) x).toAdd) 1 Y = c ⟨d Y, hY⟩ := by
    have hy : dB (LieGroups.homLieDifferential (I := Chart ED) (J := Chart EB) q Y) ∈ a :=
      hDB Y ▸ hY
    have hh := hCartan (LieGroups.homLieDifferential (I := Chart ED) (J := Chart EB) q Y) hy
    have he := mfderiv_comp_apply_of_eq (1 : D)
      (hlog.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp)) q.map_one Y
    exact he.trans (hh.trans (congrArg c (Subtype.ext (hDB Y).symm)))
  have hrange : d.toLinearMap.range = dB.toLinearMap.range ⊓ dL.toLinearMap.range := by
    change (LieGroups.homLieDifferential (I := Chart ED) (J := Chart EF) j).toLinearMap.range = _
    rw [hd, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp,
      range_homLieDifferential_inf_eq B L hB hL hD, Submodule.map_inf _ hπi]
    have hb := LieGroups.homLieDifferential_comp B.subtype π hB hπ
    have hl := LieGroups.homLieDifferential_comp L.subtype π hL hπ
    change _ = (LieGroups.homLieDifferential (I := Chart EB) (J := Chart EF)
      (π.comp B.subtype)).toLinearMap.range ⊓
      (LieGroups.homLieDifferential (I := Chart EL) (J := Chart EF) (π.comp L.subtype)).toLinearMap.range
    rw [hb, hl, ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.range_comp, LinearMap.range_comp]
  have hImage : d.toLinearMap.range = a.toSubmodule ⊔
      ⨆ α : {α : a.root // α ∈ S}, (rootSpace a α.1.1).toSubmodule := by
    let b := dB.range
    have hb : b.toSubmodule = a.toSubmodule ⊔
        ⨆ α : {α : a.root // 0 < α.1 H}, (rootSpace a α.1.1).toSubmodule := hBimage
    rw [hrange, hLimage]
    change (b ⊓ imaginaryParameterCentralizer a ν).toSubmodule = _
    rw [borel_inf_imaginaryParameterCentralizer_toSubmodule a ν H hH b hb]
    congr 1
    apply le_antisymm
    · refine iSup_le fun α ↦ ?_
      exact le_iSup (fun β : {α : a.root // α ∈ S} ↦ (rootSpace a β.1.1).toSubmodule)
        ⟨α.1, by simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using α.2⟩
    · refine iSup_le fun α ↦ ?_
      exact le_iSup (fun β : {α : a.root // 0 < α.1 H ∧ (ν (IsKilling.coroot α.1)).im = 0} ↦
        (rootSpace a β.1.1).toSubmodule)
        ⟨α.1, by simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using α.2⟩
  exact originalBorel_logarithmic_root_sum_eq_trace_ad (Chart ED) (Chart EF)
    j hj hdi r hr hri a S c (logA.comp q) hlogD hImage hCartanD X

set_option backward.isDefEq.respectTransparency false in
/-- The original Levi Lie algebra has trace-zero adjoint operators, and its
compact subgroup Lie algebra has a positive invariant form. The ambient
projection can be the identity or the original covering projection.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem originalLevi_adjoint_trace_and_compact_invariant_form
    {EG EF EL EK G F : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] [CompleteSpace EG]
    [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF] [CompleteSpace EF]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [CompleteSpace EL]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G]
    [Group F] [TopologicalSpace F] [ChartedSpace EF F] [LieGroup (Chart EF) ∞ F]
    [IsKilling ℝ (GroupLieAlgebra (Chart EF) F)]
    (L : Subgroup G) (K : Subgroup L)
    [ChartedSpace EL L] [LieGroup (Chart EL) ∞ L]
    [ChartedSpace EK K] [LieGroup (Chart EK) ∞ K]
    (hL : ContMDiff (Chart EL) (Chart EG) ∞ L.subtype)
    (hK : ContMDiff (Chart EK) (Chart EL) ∞ K.subtype)
    (π : G →* F) (hπ : ContMDiff (Chart EG) (Chart EF) ∞ π)
    (hπi : Function.Injective (LieGroups.homLieDifferential (I := Chart EG) (J := Chart EF) π))
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart EF) F)) [a.IsCartanSubalgebra]
    (ν : a →ₗ[ℝ] ℂ)
    (θ : GroupLieAlgebra (Chart EF) F ≃ₗ⁅ℝ⁆ GroupLieAlgebra (Chart EF) F)
    (hθ : IsCartanInvolution θ) (hθa : ∀ X : a, θ (X : GroupLieAlgebra (Chart EF) F) = -X)
    (hLimage : (LieGroups.homLieHom (π.comp L.subtype) (hπ.comp hL)).toLinearMap.range =
      (imaginaryParameterCentralizer a ν).toSubmodule)
    (hfix : ∀ X : GroupLieAlgebra (Chart EK) K,
      θ (LieGroups.homLieHom (π.comp (L.subtype.comp K.subtype)) (hπ.comp (hL.comp hK)) X) =
        LieGroups.homLieHom (π.comp (L.subtype.comp K.subtype)) (hπ.comp (hL.comp hK)) X) :
    let l := GroupLieAlgebra (Chart EL) L
    let k := GroupLieAlgebra (Chart EK) K
    (∀ X : l, LinearMap.trace ℝ l (LieAlgebra.ad ℝ l X) = 0) ∧
    ∃ B : LinearMap.BilinForm ℝ k, B.IsSymm ∧ (∀ X ≠ 0, 0 < B X X) ∧
      ∀ X Y Z : k, B ⁅X, Y⁆ Z = -B Y ⁅X, Z⁆ := by
  intro l k
  let Q := imaginaryParameterCentralizer a ν
  let d := LieGroups.homLieHom (π.comp L.subtype) (hπ.comp hL)
  let dk := LieGroups.homLieHom K.subtype hK
  let : Finite L.subtype.ker := by rw [Subgroup.ker_subtype]; infer_instance
  let : Finite K.subtype.ker := by rw [Subgroup.ker_subtype]; infer_instance
  have hdi : Function.Injective d := by
    change Function.Injective (LieGroups.homLieDifferential
      (I := Chart EL) (J := Chart EF) (π.comp L.subtype))
    rw [LieGroups.homLieDifferential_comp L.subtype π hL hπ]
    exact hπi.comp (injective_mfderiv_of_finite_ker L.subtype hL)
  have hdki : Function.Injective dk := injective_mfderiv_of_finite_ker K.subtype hK
  have hdQ : (d.range : Set (GroupLieAlgebra (Chart EF) F)) =
      (Q : Set (GroupLieAlgebra (Chart EF) F)) := by
    change (d.toLinearMap.range : Set (GroupLieAlgebra (Chart EF) F)) = (Q.toSubmodule : Set (GroupLieAlgebra (Chart EF) F))
    rw [hLimage]
  let e : l ≃ₗ⁅ℝ⁆ Q := (LieEquiv.ofInjective d hdi).trans (LieEquiv.ofEq _ _ hdQ)
  have he (X : l) : (e X : GroupLieAlgebra (Chart EF) F) = d X := rfl
  let u := e.toLieHom.comp dk
  have hui : Function.Injective u := e.injective.comp hdki
  have hfix' (X : k) : θ (u X : GroupLieAlgebra (Chart EF) F) = u X := by
    change θ (e (dk X) : GroupLieAlgebra (Chart EF) F) = e (dk X)
    rw [he]
    have hcomp := LieGroups.homLieDifferential_comp K.subtype (π.comp L.subtype) hK (hπ.comp hL)
    have h := hfix X
    change θ (LieGroups.homLieDifferential (I := Chart EK) (J := Chart EF)
      ((π.comp L.subtype).comp K.subtype) X) =
        LieGroups.homLieDifferential (I := Chart EK) (J := Chart EF)
          ((π.comp L.subtype).comp K.subtype) X at h
    rw [hcomp] at h
    exact h
  obtain ⟨ht, B, hs, hp, hi⟩ :=
    imaginaryLevi_adjoint_trace_and_compact_invariant_form a ν θ hθ hθa u hui hfix'
  refine ⟨?_, B, hs, hp, hi⟩
  intro X
  rw [← LinearMap.trace_conj' (LieAlgebra.ad ℝ l X) e.toLinearEquiv,
    LieAlgebra.conj_ad_apply]
  exact ht (e X)


end Langlands.RealCoveringGroups

