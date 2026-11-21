import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviBorelTrace
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSubgroupLieStructure

/-! # The logarithmic normalization on the original Levi inducing subgroup -/

noncomputable section

open LieAlgebra LieGroups LieModule
open scoped Classical ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "Chart" E:arg => 𝓘(ℝ, E)

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

attribute [local instance] tangentFiniteDimensional

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 220000 in
/-- On the Borel subgroup inside the original Levi, the restricted
logarithmic differential is surjective onto the common Cartan coordinates.
The sum of the retained positive roots evaluated on this differential
is the trace of the adjoint action on the Levi Borel Lie algebra.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem originalLeviBorel_normalization_on_comap
    {EG EF EB EL EI ED G F A R : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] [CompleteSpace EG]
    [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF] [CompleteSpace EF]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB] [CompleteSpace EB]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL]
    [NormedAddCommGroup EI] [NormedSpace ℝ EI] [FiniteDimensional ℝ EI] [CompleteSpace EI]
    [NormedAddCommGroup ED] [NormedSpace ℝ ED] [FiniteDimensional ℝ ED] [CompleteSpace ED]
    [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G]
    [Group F] [TopologicalSpace F] [ChartedSpace EF F] [LieGroup (Chart EF) ∞ F]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [IsKilling ℝ (GroupLieAlgebra (Chart EF) F)]
    (B L : Subgroup G) [IsTopologicalGroup L]
    [ChartedSpace EB B] [LieGroup (Chart EB) ∞ B]
    [ChartedSpace EL L] [LieGroup (Chart EL) ∞ L]
    [ChartedSpace EI ↥(B ⊓ L)] [LieGroup (Chart EI) ∞ ↥(B ⊓ L)]
    [ChartedSpace ED (B.comap L.subtype)] [LieGroup (Chart ED) ∞ (B.comap L.subtype)]
    (hB : ContMDiff (Chart EB) (Chart EG) ∞ B.subtype)
    (hL : ContMDiff (Chart EL) (Chart EG) ∞ L.subtype)
    (hI : ContMDiff (Chart EI) (Chart EG) ∞ (B ⊓ L).subtype)
    (π : G →* F) (hπ : ContMDiff (Chart EG) (Chart EF) ∞ π)
    (hπi : Function.Injective (homLieDifferential (I := Chart EG) (J := Chart EF) π))
    (r : F →* Rˣ) (hr : ContMDiff (Chart EF) (Chart R) ∞ r)
    (hri : Function.Injective (homLieDifferential (I := Chart EF) (J := Chart R) r))
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart EF) F))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra (Chart EF) F)]
    (H : a) (hH : ∀ α : a.root, α.1 H ≠ 0) (ν : a →ₗ[ℝ] ℂ)
    (c : a ≃ₗ[ℝ] A) (logA : B →* Multiplicative A)
    (hlog : ContMDiff (Chart EB) (Chart A) ∞ (fun x : B ↦ (logA x).toAdd))
    (hBimage : (homLieHom (π.comp B.subtype) (hπ.comp hB)).toLinearMap.range =
      a.toSubmodule ⊔ ⨆ α : {α : a.root // 0 < α.1 H}, (rootSpace a α.1.1).toSubmodule)
    (hLimage : (homLieHom (π.comp L.subtype) (hπ.comp hL)).toLinearMap.range =
      (imaginaryParameterCentralizer a ν).toSubmodule)
    (hCartan : ∀ (Y : GroupLieAlgebra (Chart EB) B)
      (hY : homLieHom (π.comp B.subtype) (hπ.comp hB) Y ∈ a),
      mfderiv (Chart EB) (Chart A) (fun b : B ↦ (logA b).toAdd) 1 Y =
        c ⟨homLieHom (π.comp B.subtype) (hπ.comp hB) Y, hY⟩) :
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
  obtain ⟨_, _, e, he, hes, heis, _⟩ :=
    exists_lieGroup_comap_subtype_of_inf (ED := EI) (EL := EL) B L
  have hEs : ContMDiff (Chart ED) (Chart EI) ∞ e :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom e.toMonoidHom hes.continuous
  have hEi : ContMDiff (Chart EI) (Chart ED) ∞ e.symm :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom e.symm.toMonoidHom heis.continuous
  let E := equivLieEquiv e hEs hEi
  let i := Subgroup.inclusion (show B ⊓ L ≤ B from inf_le_left)
  have hi : ContMDiff (Chart EI) (Chart EB) ∞ i :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom i (continuous_subtype_val.subtype_mk _)
  let ℓ := fun x : ↥(B ⊓ L) ↦ (logA (i x)).toAdd
  have hℓ : ContMDiff (Chart EI) (Chart A) ∞ ℓ := hlog.comp hi
  let dI := mfderiv (Chart EI) (Chart A) ℓ 1
  have hcomp (X : 𝔡) : d X = dI (E X) := by
    have hfun : (fun x : D ↦ (logA (q x)).toAdd) = ℓ ∘ e := by
      funext x
      have hx : i (e x) = q x := Subtype.ext (he x)
      exact congrArg (fun y : B ↦ (logA y).toAdd) hx.symm
    change mfderiv (Chart ED) (Chart A) (fun x : D ↦ (logA (q x)).toAdd) 1 X = _
    rw [hfun]
    exact mfderiv_comp_apply_of_eq (x := (1 : D)) (hℓ.mdifferentiableAt (by simp))
      (hEs.mdifferentiableAt (by simp)) e.map_one X
  have hBcartan : a.toSubmodule ≤
      (homLieHom (π.comp B.subtype) (hπ.comp hB)).toLinearMap.range := by
    rw [hBimage]
    exact le_sup_left
  have hLcartan : a.toSubmodule ≤
      (homLieHom (π.comp L.subtype) (hπ.comp hL)).toLinearMap.range := by
    rw [hLimage, imaginaryParameterCentralizer_toSubmodule]
    exact le_sup_left
  have hsurj : Function.Surjective dI := by
    intro x
    let T := c.symm x
    obtain ⟨Y, hY⟩ := hBcartan T.property
    obtain ⟨Z, hZ⟩ := hLcartan T.property
    have hYZ : homLieDifferential (I := Chart EB) (J := Chart EG) B.subtype Y =
        homLieDifferential (I := Chart EL) (J := Chart EG) L.subtype Z := by
      apply hπi
      have heB := DFunLike.congr_fun (homLieDifferential_comp B.subtype π hB hπ) Y
      have heL := DFunLike.congr_fun (homLieDifferential_comp L.subtype π hL hπ) Z
      exact heB.symm.trans ((hY.trans hZ.symm).trans heL)
    obtain ⟨X, hX, _⟩ := exists_tangent_inf_of_eq_ambient B L hB hL hI Y Z hYZ
    change homLieDifferential (I := Chart EI) (J := Chart EB) i X = Y at hX
    refine ⟨X, ?_⟩
    have hYa : homLieHom (π.comp B.subtype) (hπ.comp hB) Y ∈ a := hY.symm ▸ T.property
    have hD := mfderiv_comp_apply_of_eq (x := (1 : ↥(B ⊓ L)))
      (hlog.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp)) i.map_one X
    change dI X = _ at hD
    rw [hD]
    change mfderiv (Chart EB) (Chart A) (fun b : B ↦ (logA b).toAdd) 1
      (homLieDifferential (I := Chart EI) (J := Chart EB) i X) = x
    rw [hX, hCartan Y hYa]
    exact (congrArg c (Subtype.ext hY)).trans (c.apply_symm_apply x)
  refine ⟨fun x ↦ ?_, fun X ↦ ?_⟩
  · obtain ⟨Y, hY⟩ := hsurj x
    exact ⟨E.symm Y, (hcomp _).trans ((congrArg dI (E.apply_symm_apply Y)).trans hY)⟩
  · rw [hcomp, ← LinearMap.trace_conj' (LieAlgebra.ad ℝ 𝔡 X) E.toLinearEquiv,
      LieAlgebra.conj_ad_apply]
    have htrace := originalLeviBorel_restricted_logarithmic_root_sum_eq_trace_ad
      B L hB hL hI π hπ hπi r hr hri a H hH ν c logA hlog hBimage hLimage hCartan (E X)
    exact htrace

end Langlands.RealCoveringGroups

