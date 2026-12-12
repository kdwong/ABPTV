import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalNormalizedInducingDuality
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactTangentGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryLeviCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactIntersection

/-! # The logarithmic normalization on the original Levi inducing subgroup -/

noncomputable section

open LieAlgebra LieGroups LieModule
open scoped Classical ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "Chart" E:arg => 𝓘(ℝ, E)

local instance tangentFiniteDimensional {E Q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group Q] [TopologicalSpace Q] [ChartedSpace E Q] :
    FiniteDimensional ℝ (GroupLieAlgebra (Chart E) Q) :=
  inferInstanceAs (FiniteDimensional ℝ E)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- The differential of the restricted logarithm on the linear Levi Borel
is surjective. The sum of the retained positive roots evaluated on it is
the trace of the Borel adjoint action.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem originalLinearLeviBorel_logarithmic_surjective_and_trace
    {EG EB EL EI ED G A : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] [CompleteSpace EG]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB] [CompleteSpace EB]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [CompleteSpace EL]
    [NormedAddCommGroup EI] [NormedSpace ℝ EI] [FiniteDimensional ℝ EI] [CompleteSpace EI]
    [NormedAddCommGroup ED] [NormedSpace ℝ ED] [FiniteDimensional ℝ ED] [CompleteSpace ED]
    [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [IsKilling ℝ (GroupLieAlgebra (Chart EG) G)]
    (B L : Subgroup G) [IsTopologicalGroup L]
    [ChartedSpace EB B] [LieGroup (Chart EB) ∞ B]
    [ChartedSpace EL L] [LieGroup (Chart EL) ∞ L]
    [ChartedSpace EI ↥(B ⊓ L)] [LieGroup (Chart EI) ∞ ↥(B ⊓ L)]
    [ChartedSpace ED (B.comap L.subtype)] [LieGroup (Chart ED) ∞ (B.comap L.subtype)]
    (hB : ContMDiff (Chart EB) (Chart EG) ∞ B.subtype)
    (hL : ContMDiff (Chart EL) (Chart EG) ∞ L.subtype)
    (hI : ContMDiff (Chart EI) (Chart EG) ∞ (B ⊓ L).subtype)
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart EG) G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra (Chart EG) G)]
    (H : a) (hH : ∀ α : a.root, α.1 H ≠ 0) (ν : a →ₗ[ℝ] ℂ)
    (c : a ≃ₗ[ℝ] A) (logA : B →* Multiplicative A)
    (hlog : ContMDiff (Chart EB) (Chart A) ∞ (fun b : B ↦ (logA b).toAdd))
    (hBimage : (homLieHom B.subtype hB).toLinearMap.range =
      a.toSubmodule ⊔ ⨆ α : {α : a.root // 0 < α.1 H}, (rootSpace a α.1.1).toSubmodule)
    (hLimage : (homLieHom L.subtype hL).toLinearMap.range =
      (imaginaryParameterCentralizer a ν).toSubmodule)
    (hCartan : ∀ (Y : GroupLieAlgebra (Chart EB) B) (hY : homLieHom B.subtype hB Y ∈ a),
      mfderiv (Chart EB) (Chart A) (fun b : B ↦ (logA b).toAdd) 1 Y =
        c ⟨homLieHom B.subtype hB Y, hY⟩) :
    let D := B.comap L.subtype
    let q := L.subtype.subgroupComap B
    let 𝔡 := GroupLieAlgebra (Chart ED) D
    let d := mfderiv (Chart ED) (Chart A) (fun x : D ↦ (logA (q x)).toAdd) 1
    let roots := (Finset.univ.filter (fun α : a.root ↦
      0 < α.1 H ∧ (ν (IsKilling.coroot α.1)).im = 0)).image
      (fun α ↦ (α.1 : a →ₗ[ℝ] ℝ).comp c.symm.toLinearMap)
    Function.Surjective d ∧
      ∀ X : 𝔡, (∑ α ∈ roots, α) (d X) = LinearMap.trace ℝ 𝔡 (LieAlgebra.ad ℝ 𝔡 X) := by
  intro D q 𝔡 d roots
  have hq : ContMDiff (Chart ED) (Chart EB) ∞ q :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom q
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  let j := L.subtype.comp D.subtype
  have hj : ContMDiff (Chart ED) (Chart EG) ∞ j := hB.comp hq
  let dj := homLieHom j hj
  have hji : Function.Injective dj := by
    let : Finite j.ker := by
      rw [MonoidHom.ker_eq_bot j (L.subtype_injective.comp D.subtype_injective)]
      infer_instance
    exact injective_mfderiv_of_finite_ker j hj
  let e := subgroupComapSubtypeInfEquiv B L
  have hEs : ContMDiff (Chart ED) (Chart EI) ∞ e :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom e.toMulEquiv.toMonoidHom e.continuous
  have hEi : ContMDiff (Chart EI) (Chart ED) ∞ e.symm :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom e.symm.toMulEquiv.toMonoidHom e.symm.continuous
  let E := equivLieEquiv e.toMulEquiv hEs hEi
  have heJ : (B ⊓ L).subtype.comp e.toMulEquiv.toMonoidHom = j := MonoidHom.ext fun _ ↦ rfl
  have hde := homLieDifferential_comp e.toMulEquiv.toMonoidHom (B ⊓ L).subtype hEs hI
  rw [heJ] at hde
  let S := Finset.univ.filter (fun α : a.root ↦
    0 < α.1 H ∧ (ν (IsKilling.coroot α.1)).im = 0)
  have hrange : dj.toLinearMap.range =
      (homLieHom B.subtype hB).toLinearMap.range ⊓ (homLieHom L.subtype hL).toLinearMap.range := by
    change (homLieDifferential (I := Chart ED) (J := Chart EG) j).toLinearMap.range = _
    rw [hde, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp]
    change Submodule.map _ E.toLinearEquiv.toLinearMap.range = _
    rw [E.toLinearEquiv.range, Submodule.map_top]
    exact range_homLieDifferential_inf_eq B L hB hL hI
  have hImage : dj.toLinearMap.range = a.toSubmodule ⊔
      ⨆ α : {α : a.root // α ∈ S}, (rootSpace a α.1.1).toSubmodule := by
    let b := (homLieHom B.subtype hB).range
    rw [hrange, hLimage]
    change (b ⊓ imaginaryParameterCentralizer a ν).toSubmodule = _
    rw [borel_inf_imaginaryParameterCentralizer_toSubmodule a ν H hH b hBimage]
    congr 1
    apply le_antisymm
    · exact iSup_le fun α ↦ le_iSup (fun β : {α : a.root // α ∈ S} ↦
        (rootSpace a β.1.1).toSubmodule)
          ⟨α.1, by simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using α.2⟩
    · exact iSup_le fun α ↦ le_iSup (fun β : {α : a.root //
          0 < α.1 H ∧ (ν (IsKilling.coroot α.1)).im = 0} ↦ (rootSpace a β.1.1).toSubmodule)
          ⟨α.1, by simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using α.2⟩
  have hCartanD (X : 𝔡) (hX : dj X ∈ a) : d X = c ⟨dj X, hX⟩ := by
    let Y := homLieDifferential (I := Chart ED) (J := Chart EB) q X
    have heq : dj X = homLieHom B.subtype hB Y :=
      DFunLike.congr_fun (homLieDifferential_comp q B.subtype hq hB) X
    have hY : homLieHom B.subtype hB Y ∈ a := heq ▸ hX
    exact (mfderiv_comp_apply_of_eq (1 : D) (hlog.mdifferentiableAt (by simp))
      (hq.mdifferentiableAt (by simp)) q.map_one X).trans
        ((hCartan Y hY).trans (congrArg c (Subtype.ext heq.symm)))
  have hCartanRange : a.toSubmodule ≤ dj.toLinearMap.range := hImage.symm ▸ le_sup_left
  refine ⟨fun x ↦ ?_, fun X ↦ ?_⟩
  · obtain ⟨Y, hY⟩ := hCartanRange (c.symm x).property
    exact ⟨Y, (hCartanD Y (hY.symm ▸ (c.symm x).property)).trans
      ((congrArg c (Subtype.ext hY)).trans (c.apply_symm_apply x))⟩
  · exact borel_logarithmic_root_sum_eq_trace_ad (Chart ED) (Chart EG)
      j hj hji a S c (logA.comp q) (hlog.comp hq) hImage hCartanD X

end Langlands.RealCoveringGroups
