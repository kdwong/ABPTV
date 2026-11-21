import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponential
import LieGroups.HomomorphismDifferential
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-!
# Tangent spaces of the parabolic and compact inclusions

Home entry: `unitary_shimura.parabolic_compact_differential`.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {G EG EP EK EC : Type*}
  [Group G] [TopologicalSpace G] [T2Space G]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC]
  (P K : Subgroup G)
  [ChartedSpace EP P] [LieGroup 𝓘(ℝ, EP) ∞ P]
  [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
  [ChartedSpace EC ↥(P ⊓ K)] [LieGroup 𝓘(ℝ, EC) ∞ ↥(P ⊓ K)]

local notation "Chart" V:arg => 𝓘(ℝ, V)

set_option backward.isDefEq.respectTransparency false in
/-- For the inherited Lie structures, every pair of tangent vectors with
the same image in the ambient group comes from a tangent vector of the
actual intersection subgroup.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem exists_tangent_inf_of_eq_ambient
    (hP : ContMDiff (Chart EP) (Chart EG) ∞ P.subtype)
    (hK : ContMDiff (Chart EK) (Chart EG) ∞ K.subtype)
    (hC : ContMDiff (Chart EC) (Chart EG) ∞ (P ⊓ K).subtype)
    (Y : GroupLieAlgebra (Chart EP) P) (Z : GroupLieAlgebra (Chart EK) K)
    (hYZ : LieGroups.homLieDifferential (I := Chart EP) (J := Chart EG) P.subtype Y = LieGroups.homLieDifferential (I := Chart EK) (J := Chart EG) K.subtype Z) :
    let j := Subgroup.inclusion (show P ⊓ K ≤ P from inf_le_left)
    let i := Subgroup.inclusion (show P ⊓ K ≤ K from inf_le_right)
    ∃ X : GroupLieAlgebra (Chart EC) ↥(P ⊓ K),
      LieGroups.homLieDifferential (I := Chart EC) (J := Chart EP) j X = Y ∧ LieGroups.homLieDifferential (I := Chart EC) (J := Chart EK) i X = Z := by
  intro j i
  let C := P ⊓ K
  let a := LieGroups.homLieDifferential (I := Chart EP) (J := Chart EG) P.subtype
  let b := LieGroups.homLieDifferential (I := Chart EK) (J := Chart EG) K.subtype
  let X₀ := a Y
  let γ : ℝ → G := fun t ↦ lieGroupExp (I := Chart EG) (t • X₀)
  have hγ : ContMDiff (Chart ℝ) (Chart EG) ∞ γ := contMDiff_lieGroupExp_smul X₀
  have hγ₀ : γ 0 = 1 := by simp [γ, lieGroupExp_zero]
  have hγmem (t : ℝ) : γ t ∈ C := by
    have hp := lieGroupExp_naturality P.subtype hP (t • Y)
    have hk := lieGroupExp_naturality K.subtype hK (t • Z)
    change ((lieGroupExp (I := Chart EP) (t • Y) : P) : G) = lieGroupExp (I := Chart EG) (a (t • Y)) at hp
    change ((lieGroupExp (I := Chart EK) (t • Z) : K) : G) = lieGroupExp (I := Chart EG) (b (t • Z)) at hk
    rw [map_smul] at hp hk
    change a Y = b Z at hYZ
    rw [← hYZ] at hk
    change lieGroupExp (I := Chart EG) (t • a Y) ∈ P ∧ lieGroupExp (I := Chart EG) (t • a Y) ∈ K
    constructor
    · rw [← hp]
      exact (lieGroupExp (I := Chart EP) (t • Y) : P).property
    · rw [← hk]
      exact (lieGroupExp (I := Chart EK) (t • Z) : K).property
  let η : ℝ → C := fun t ↦ ⟨γ t, hγmem t⟩
  have hη₀ : η 0 = 1 := Subtype.ext hγ₀
  have hηcont : Continuous η := hγ.continuous.subtype_mk _
  let : Finite P.subtype.ker := by rw [Subgroup.ker_subtype]; infer_instance
  let : Finite K.subtype.ker := by rw [Subgroup.ker_subtype]; infer_instance
  let : Finite C.subtype.ker := by rw [Subgroup.ker_subtype]; infer_instance
  have hai : Function.Injective a := injective_mfderiv_of_finite_ker P.subtype hP
  have hbi : Function.Injective b := injective_mfderiv_of_finite_ker K.subtype hK
  have hci := injective_mfderiv_of_finite_ker C.subtype hC
  have hη : ContMDiffAt (Chart ℝ) (Chart EC) ∞ η 0 := by
    apply contMDiffAt_of_comp_of_injective_mfderiv (f := C.subtype) (J := Chart EG)
    · rw [hη₀]
      exact hC.contMDiffAt
    · rw [hη₀]
      exact hci
    · exact hηcont.continuousAt
    · exact hγ.contMDiffAt
  let X : GroupLieAlgebra (Chart EC) C := mfderiv (Chart ℝ) (Chart EC) η 0 (1 : ℝ)
  have hX : LieGroups.homLieDifferential (I := Chart EC) (J := Chart EG) C.subtype X = a Y := by
    have hchain := mfderiv_comp_apply_of_eq (0 : ℝ) (hC.mdifferentiableAt (by simp))
      (hη.mdifferentiableAt (by simp)) hη₀ (1 : ℝ)
    exact hchain.symm.trans (mfderiv_lieGroupExp_smul_zero X₀)
  have hj : ContMDiff (Chart EC) (Chart EP) ∞ j :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom j (continuous_subtype_val.subtype_mk _)
  have hi : ContMDiff (Chart EC) (Chart EK) ∞ i :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom i (continuous_subtype_val.subtype_mk _)
  have hPcomp : LieGroups.homLieDifferential (I := Chart EC) (J := Chart EG) C.subtype X = a (LieGroups.homLieDifferential (I := Chart EC) (J := Chart EP) j X) :=
    DFunLike.congr_fun (LieGroups.homLieDifferential_comp j P.subtype hj hP) X
  have hKcomp : LieGroups.homLieDifferential (I := Chart EC) (J := Chart EG) C.subtype X = b (LieGroups.homLieDifferential (I := Chart EC) (J := Chart EK) i X) :=
    DFunLike.congr_fun (LieGroups.homLieDifferential_comp i K.subtype hi hK) X
  exact ⟨X, hai (hPcomp.symm.trans hX), hbi (hKcomp.symm.trans (hX.trans hYZ))⟩

set_option backward.isDefEq.respectTransparency false in
/-- The tangent image of the actual intersection of two Lie subgroups is
the intersection of their tangent images.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem range_homLieDifferential_inf_eq
    (hP : ContMDiff (Chart EP) (Chart EG) ∞ P.subtype)
    (hK : ContMDiff (Chart EK) (Chart EG) ∞ K.subtype)
    (hC : ContMDiff (Chart EC) (Chart EG) ∞ (P ⊓ K).subtype) :
    (LieGroups.homLieDifferential (I := Chart EC) (J := Chart EG)
      (P ⊓ K).subtype).toLinearMap.range =
      (LieGroups.homLieDifferential (I := Chart EP) (J := Chart EG) P.subtype).toLinearMap.range ⊓
        (LieGroups.homLieDifferential (I := Chart EK) (J := Chart EG) K.subtype).toLinearMap.range := by
  let C := P ⊓ K
  let j := Subgroup.inclusion (show C ≤ P from inf_le_left)
  let i := Subgroup.inclusion (show C ≤ K from inf_le_right)
  let dC := LieGroups.homLieDifferential (I := Chart EC) (J := Chart EG) C.subtype
  let dP := LieGroups.homLieDifferential (I := Chart EP) (J := Chart EG) P.subtype
  let dK := LieGroups.homLieDifferential (I := Chart EK) (J := Chart EG) K.subtype
  let dj := LieGroups.homLieDifferential (I := Chart EC) (J := Chart EP) j
  let di := LieGroups.homLieDifferential (I := Chart EC) (J := Chart EK) i
  have hj : ContMDiff (Chart EC) (Chart EP) ∞ j :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom j (continuous_subtype_val.subtype_mk _)
  have hi : ContMDiff (Chart EC) (Chart EK) ∞ i :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom i (continuous_subtype_val.subtype_mk _)
  have hPC (X : GroupLieAlgebra (Chart EC) C) : dC X = dP (dj X) :=
    DFunLike.congr_fun (LieGroups.homLieDifferential_comp j P.subtype hj hP) X
  have hKC (X : GroupLieAlgebra (Chart EC) C) : dC X = dK (di X) :=
    DFunLike.congr_fun (LieGroups.homLieDifferential_comp i K.subtype hi hK) X
  change dC.toLinearMap.range = dP.toLinearMap.range ⊓ dK.toLinearMap.range
  ext v
  constructor
  · rintro ⟨X, rfl⟩
    exact ⟨⟨dj X, (hPC X).symm⟩, ⟨di X, (hKC X).symm⟩⟩
  · rintro ⟨⟨Y, hY⟩, ⟨Z, hZ⟩⟩
    obtain ⟨X, hX, _⟩ := exists_tangent_inf_of_eq_ambient P K hP hK hC Y Z (hY.trans hZ.symm)
    change dj X = Y at hX
    exact ⟨X, (hPC X).trans ((congrArg dP hX).trans hY)⟩


omit [T2Space G] [FiniteDimensional ℝ EG] [LieGroup (Chart EG) ∞ G]
  [FiniteDimensional ℝ EK] [LieGroup (Chart EK) ∞ K] in
set_option backward.isDefEq.respectTransparency false in
/-- The tangent sum with the compact subgroup remains surjective after
enlarging the minimal inducing subgroup to a parabolic subgroup with its
inherited Lie structure.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem surjective_parabolicCompactTangentSum_of_le
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    (B : Subgroup G) [ChartedSpace EB B] [LieGroup (Chart EB) ∞ B]
    (hBP : B ≤ P)
    (hP : ContMDiff (Chart EP) (Chart EG) ∞ P.subtype)
    (hSpan : Function.Surjective ((LieGroups.homLieDifferential (I := Chart EB) (J := Chart EG) B.subtype).toLinearMap.coprod
      (LieGroups.homLieDifferential (I := Chart EK) (J := Chart EG) K.subtype).toLinearMap)) :
    Function.Surjective ((LieGroups.homLieDifferential (I := Chart EP) (J := Chart EG) P.subtype).toLinearMap.coprod
      (LieGroups.homLieDifferential (I := Chart EK) (J := Chart EG) K.subtype).toLinearMap) := by
  let i := Subgroup.inclusion hBP
  have hi : ContMDiff (Chart EB) (Chart EP) ∞ i :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom i (continuous_subtype_val.subtype_mk _)
  intro X
  obtain ⟨⟨Y, Z⟩, hYZ⟩ := hSpan X
  refine ⟨⟨LieGroups.homLieDifferential (I := Chart EB) (J := Chart EP) i Y, Z⟩, ?_⟩
  have hcomp : LieGroups.homLieDifferential (I := Chart EB) (J := Chart EG) B.subtype Y =
      LieGroups.homLieDifferential (I := Chart EP) (J := Chart EG) P.subtype (LieGroups.homLieDifferential (I := Chart EB) (J := Chart EP) i Y) :=
    DFunLike.congr_fun (LieGroups.homLieDifferential_comp i P.subtype hi hP) Y
  change LieGroups.homLieDifferential (I := Chart EP) (J := Chart EG) P.subtype (LieGroups.homLieDifferential (I := Chart EB) (J := Chart EP) i Y) +
    LieGroups.homLieDifferential (I := Chart EK) (J := Chart EG) K.subtype Z = X
  rw [← hcomp]
  exact hYZ

end Langlands.RealCoveringGroups
