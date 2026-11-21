import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2LieAlgebra
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupDifferential
import TauCeti.Geometry.Lie.InvariantVectorField.Basic

/-! # Differentiation of the inverse-transpose relation -/

noncomputable section

open Matrix
open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- If a smooth map intertwines an identity-preserving map with inversion
followed by a continuous linear operator, its differential intertwines
the differentiated map with the negative of that operator.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem mfderiv_comp_inv_linear
    {E H G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [Group G] [TopologicalSpace G] [ChartedSpace H G]
    [LieGroup I ∞ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : G → F) (hm : ContMDiff I 𝓘(ℝ, F) ∞ m) (T : F →L[ℝ] F)
    (θ : G → G) (hs : ContMDiff I I ∞ θ) (hs₁ : θ 1 = 1)
    (hθ : ∀ g, m (θ g) = T (m g⁻¹)) (X : GroupLieAlgebra I G) :
    (mfderiv I 𝓘(ℝ, F) m 1 (mfderiv I I θ 1 X) : F) =
      -T (mfderiv I 𝓘(ℝ, F) m 1 X) := by
  let v : G → G := Inv.inv
  let Iₘ := 𝓘(ℝ, F)
  let : LieGroup I (minSmoothness ℝ 3) G :=
    LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
  have hT : ContMDiff Iₘ Iₘ ∞ T := T.contDiff.contMDiff
  have hv : ContMDiff I I ∞ v := contMDiff_inv I ∞
  have h₁ := mfderiv_comp_apply_of_eq (I := I) (I' := I) (I'' := Iₘ)
    (x := (1 : G)) (f := θ) (g := m) (hm.mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp)) hs₁ X
  have h₂ := mfderiv_comp_apply_of_eq (I := I) (I' := I) (I'' := Iₘ)
    (x := (1 : G)) (f := v) (g := m) (hm.mdifferentiableAt (by simp))
    (hv.mdifferentiableAt (by simp)) (inv_one : v 1 = 1) X
  rw [GroupLieAlgebra.mfderiv_inv_one_apply (I := I), map_neg] at h₂
  have h₃ := mfderiv_comp_apply (I := I) (I' := Iₘ) (I'' := Iₘ)
    (x := (1 : G)) (f := m ∘ v) (g := T) (hT.mdifferentiableAt (by simp))
    ((hm.comp hv).mdifferentiableAt (by simp)) X
  have he : m ∘ θ = T ∘ m ∘ v := funext hθ
  rw [← he, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv, h₂] at h₃
  exact h₁.symm.trans (h₃.trans (map_neg T _))

local notation "S" => RealCoveringGroup.RealSL 2
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local notation "𝔰" => GroupLieAlgebra I₂ S

/-- Inverse transpose is smooth in the original atlas of the rank-one group.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem contMDiff_sl2InverseTranspose :
    ContMDiff I₂ I₂ ∞ (fun g : S ↦ Matrix.SpecialLinearGroup.transpose g⁻¹) := by
  apply contMDiff_toRealSL_of_entries
  intro i j
  exact (contMDiff_sl2Entry j i).comp (contMDiff_inv I₂ ∞)

open scoped Matrix.Norms.Elementwise in
set_option backward.isDefEq.respectTransparency false in
/-- In the original rank-one atlas the tangent of inverse transpose
is the standard negative-transpose Lie automorphism.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem sl2TangentLieEquiv_inverseTranspose (X : 𝔰) :
    sl2TangentLieEquiv
      (mfderiv I₂ I₂ (fun g : S ↦ Matrix.SpecialLinearGroup.transpose g⁻¹) 1 X) =
      sl2NegativeTranspose (sl2TangentLieEquiv X) := by
  apply Subtype.ext
  let T : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toLinearMap.toContinuousLinearMap
  exact mfderiv_comp_inv_linear (I := I₂)
    (fun g : S ↦ g.val) contMDiff_sl2Inclusion T _
    contMDiff_sl2InverseTranspose (by apply Subtype.ext; simp) (fun _ ↦ rfl) X

end Langlands.RealCoveringGroups
