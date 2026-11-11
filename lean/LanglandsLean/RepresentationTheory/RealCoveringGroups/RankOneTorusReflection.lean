import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneRotationLift
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2DiagonalDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearRankOneIntegration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootHomomorphismIntegration

/-!
# The tangent action of the rank-one reflection

The original quarter rotation in the real special linear group inverts
the positive diagonal. Its image under a smooth homomorphism negates
the image of the diagonal tangent generator. In a faithfully linear Lie group,
it fixes the kernel of the normalized root and hence acts on the Cartan by
the corresponding reflection.
-/

noncomputable section

open scoped ContDiff Manifold Matrix

namespace Langlands.RealCoveringGroups

local notation "S" => RealCoveringGroup.RealSL 2
local notation "IS" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, ℝ)

local instance : LieGroup IS (minSmoothness ℝ 3) S :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

private theorem sl2_quarter_conj_diagonal (t : ℝ) :
    MulAut.conj (sl2Rotation (Real.pi / 2)) (sl2Diagonal t) = sl2Diagonal (-t) := by
  change sl2Rotation (Real.pi / 2) * sl2Diagonal t * (sl2Rotation (Real.pi / 2))⁻¹ =
    sl2Diagonal (-t)
  apply (mul_inv_eq_iff_eq_mul).2
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Rotation, sl2Diagonal,
      Matrix.SpecialLinearGroup.diag2_coe', Matrix.mul_apply, Fin.sum_univ_two,
      Real.sin_pi_div_two, Real.cos_pi_div_two, Real.exp_neg]

set_option backward.isDefEq.respectTransparency false in
/-- Conjugation by the original quarter rotation negates the positive diagonal tangent. -/
theorem sl2_quarter_lieAdjoint_diagonal :
    LieGroups.lieAdjoint (I := IS) (sl2Rotation (Real.pi / 2))
      (sl2TangentLieEquiv.symm sl2H) = -(sl2TangentLieEquiv.symm sl2H) := by
  let n := sl2Rotation (Real.pi / 2)
  let v := sl2TangentLieEquiv.symm sl2H
  have hv : @Eq (ℝ × ℝ × ℝ) (mfderiv IR IS sl2Diagonal 0 (1 : ℝ)) v := by
    apply sl2TangentLieEquiv.injective
    exact sl2TangentLinearEquiv_diagonal_generator.trans
      (sl2TangentLieEquiv.apply_symm_apply sl2H).symm
  have hleft := mfderiv_comp_apply_of_eq (0 : ℝ)
    ((LieGroups.contMDiff_conjugation (I := IS) n).mdifferentiableAt (x := (1 : S)) (by simp))
    (contMDiff_sl2Diagonal.mdifferentiableAt (by simp)) sl2Diagonal_zero (1 : ℝ)
  have hneg : ContMDiff IR IR ∞ (fun t : ℝ ↦ -t) := contDiff_neg.contMDiff
  have hright := mfderiv_comp_apply_of_eq (0 : ℝ)
    (contMDiff_sl2Diagonal.mdifferentiableAt (x := (0 : ℝ)) (by simp))
    (hneg.mdifferentiableAt (by simp)) (neg_zero : -(0 : ℝ) = 0) (1 : ℝ)
  have hd : @Eq ℝ (mfderiv IR IR (fun t : ℝ ↦ -t) 0 (1 : ℝ)) (-1) := by
    have h : HasFDerivAt (fun t : ℝ ↦ -t) (-(ContinuousLinearMap.id ℝ ℝ)) 0 :=
      (hasFDerivAt_id (0 : ℝ)).neg
    erw [mfderiv_eq_fderiv, h.fderiv]
    rfl
  have he := congrArg (fun f : ℝ → S ↦ (mfderiv IR IS f 0 (1 : ℝ) : ℝ × ℝ × ℝ))
    (funext sl2_quarter_conj_diagonal)
  have hr : @Eq (ℝ × ℝ × ℝ) (mfderiv IR IS (fun t ↦ sl2Diagonal (-t)) 0 (1 : ℝ)) (-v) :=
    hright.trans ((congrArg (fun x : ℝ ↦ (mfderiv IR IS sl2Diagonal 0 x : ℝ × ℝ × ℝ)) hd).trans
      ((mfderiv IR IS sl2Diagonal 0).map_neg 1 |>.trans (congrArg Neg.neg hv)))
  have hl : @Eq (ℝ × ℝ × ℝ) (mfderiv IR IS (fun t ↦ MulAut.conj n (sl2Diagonal t)) 0 (1 : ℝ))
      (LieGroups.lieAdjoint (I := IS) n v) :=
    hleft.trans (congrArg (fun x : ℝ × ℝ × ℝ ↦
      (mfderiv IS IS (MulAut.conj n) (1 : S) x : ℝ × ℝ × ℝ)) hv)
  exact hl.symm.trans (he.trans hr)

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

set_option backward.isDefEq.respectTransparency false in
/-- The image of the quarter rotation negates the image of the diagonal generator
under the differential of a smooth rank-one homomorphism. -/
theorem rankOne_quarter_lieAdjoint_diagonal (Φ : S →* G) (hΦ : ContMDiff IS I ∞ Φ) :
    let v := LieGroups.homLieDifferential (I := IS) (J := I) Φ (sl2TangentLieEquiv.symm sl2H)
    LieGroups.lieAdjoint (I := I) (Φ (sl2Rotation (Real.pi / 2))) v = -v := by
  dsimp only
  rw [← LieGroups.homLieDifferential_adjoint Φ hΦ, sl2_quarter_lieAdjoint_diagonal, map_neg]

variable [CompleteSpace E] [BoundarylessManifold I G] [T2Space G]

set_option backward.isDefEq.respectTransparency false in
/-- If the adjoint action along a smooth curve through the identity fixes the
image of the rank-one differential, the rank-one subgroup fixes the curve's
tangent at the identity. -/
theorem rankOne_lieAdjoint_eq_self_of_curve_fixes_differential
    (Φ : S →* G) (hΦ : ContMDiff IS I ∞ Φ) (c : ℝ → G) (hc : ContMDiff IR I ∞ c)
    (hzero : c 0 = 1)
    (hfix : ∀ (t : ℝ) (v : GroupLieAlgebra IS S),
      LieGroups.lieAdjoint (I := I) (c t) (LieGroups.homLieDifferential (I := IS) (J := I) Φ v) =
        LieGroups.homLieDifferential (I := IS) (J := I) Φ v)
    (x : S) :
    LieGroups.lieAdjoint (I := I) (Φ x) (mfderiv IR I c 0 (1 : ℝ)) =
      mfderiv IR I c 0 (1 : ℝ) := by
  let : ConnectedSpace S := sl2UniversalProjection_surjective.connectedSpace
    contMDiff_sl2UniversalCoverProjection.continuous
  have hconj (t : ℝ) : (MulAut.conj (c t)).toMonoidHom.comp Φ = Φ := by
    have hs := LieGroups.contMDiff_conjugation (I := I) (c t)
    apply LieGroups.hom_eq_of_homLieDifferential_eq _ _ (hs.comp hΦ) hΦ
    rw [LieGroups.homLieDifferential_comp Φ _ hΦ hs]
    ext v
    exact hfix t v
  have he : (MulAut.conj (Φ x) : G → G) ∘ c = c := by
    funext t
    have ht := DFunLike.congr_fun (hconj t) x
    change c t * Φ x * (c t)⁻¹ = Φ x at ht
    change Φ x * c t * (Φ x)⁻¹ = c t
    exact mul_inv_eq_iff_eq_mul.mpr (mul_inv_eq_iff_eq_mul.mp ht).symm
  have hd := mfderiv_comp_apply_of_eq (0 : ℝ)
    ((LieGroups.contMDiff_conjugation (I := I) (Φ x)).mdifferentiableAt (x := (1 : G)) (by simp))
    (hc.mdifferentiableAt (by simp)) hzero (1 : ℝ)
  rw [he] at hd
  exact hd.symm

section Linear

attribute [local instance] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

set_option backward.isDefEq.respectTransparency false in
/-- Exponentials of commuting tangent vectors commute in a real Lie group with
a faithful smooth representation in the units of a real Banach algebra. -/
theorem commute_lieGroupExp_of_lie_eq_zero_of_faithful
    (ρ : G →* Bˣ) (hρ : ContMDiff I 𝓘(ℝ, B) ∞ ρ) (hi : Function.Injective ρ)
    (X Y : GroupLieAlgebra I G) (hXY : ⁅X, Y⁆ = 0) :
    Commute (lieGroupExp X) (lieGroupExp Y) := by
  let d := (LieGroups.unitsLieAlgebraEquiv (A := B)).toLieHom.comp (LieGroups.homLieHom ρ hρ)
  have h : ⁅d X, d Y⁆ = 0 := by rw [← d.map_lie, hXY, map_zero]
  have hc : Commute (d X) (d Y) := sub_eq_zero.mp h
  change lieGroupExp X * lieGroupExp Y = lieGroupExp Y * lieGroupExp X
  apply hi
  rw [map_mul, map_mul, lieGroupExp_naturality ρ hρ X, lieGroupExp_naturality ρ hρ Y]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, units_val_lieGroupExp, units_val_lieGroupExp]
  exact hc.exp.eq

set_option backward.isDefEq.respectTransparency false in
/-- The adjoint action of an exponential fixes every tangent vector commuting
with its generator in a faithfully linear real Lie group. -/
theorem lieAdjoint_lieGroupExp_eq_self_of_lie_eq_zero_of_faithful
    (ρ : G →* Bˣ) (hρ : ContMDiff I 𝓘(ℝ, B) ∞ ρ) (hi : Function.Injective ρ)
    (X Y : GroupLieAlgebra I G) (hXY : ⁅X, Y⁆ = 0) :
    LieGroups.lieAdjoint (I := I) (lieGroupExp Y) X = X := by
  obtain ⟨c, ⟨hc, hc0, hcm, hcd⟩, _⟩ := exists_unique_smooth_oneParameter (I := I) X
  have he : (MulAut.conj (lieGroupExp Y) : G → G) ∘ c = c := by
    funext t
    have h := oneParameter_eq_lieGroupExp hc hc0 hcm t
    rw [hcd] at h
    have ht : ⁅t • X, Y⁆ = 0 := by rw [smul_lie, hXY, smul_zero]
    have hcomm := commute_lieGroupExp_of_lie_eq_zero_of_faithful ρ hρ hi _ _ ht
    change lieGroupExp Y * c t * (lieGroupExp Y)⁻¹ = c t
    rw [h, ← hcomm.eq, mul_inv_cancel_right]
  have hd := mfderiv_comp_apply_of_eq (0 : ℝ)
    ((LieGroups.contMDiff_conjugation (I := I) (lieGroupExp Y)).mdifferentiableAt
      (x := (1 : G)) (by simp)) (hc.mdifferentiableAt (by simp)) hc0 (1 : ℝ)
  rw [he, hcd] at hd
  exact hd.symm

set_option backward.isDefEq.respectTransparency false in
/-- The image of the quarter rotation under the integration of a normalized
rank-one Lie homomorphism acts on the original Cartan by the root reflection. -/
theorem rankOne_quarter_lieAdjoint_cartan_of_faithful
    (ρ : G →* Bˣ) (hρ : ContMDiff I 𝓘(ℝ, B) ∞ ρ) (hi : Function.Injective ρ)
    (a : LieSubalgebra ℝ (GroupLieAlgebra I G)) (α : a →ₗ[ℝ] ℝ)
    (θ : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G)
    (hθ : ∀ x : a, θ x = -(x : GroupLieAlgebra I G))
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G)
    (hH : φ sl2H ∈ a) (hαH : α ⟨φ sl2H, hH⟩ = 2)
    (hE : ∀ x : a, ⁅(x : GroupLieAlgebra I G), φ sl2E⁆ = α x • φ sl2E)
    (hφ : ∀ X, φ (sl2NegativeTranspose X) = θ (φ X))
    (Φ : S →* G) (hΦ : ContMDiff IS I ∞ Φ)
    (hd : ∀ v : GroupLieAlgebra IS S, mfderiv IS I Φ 1 v = φ (sl2TangentLieEquiv v))
    (x : a) :
    LieGroups.lieAdjoint (I := I) (Φ (sl2Rotation (Real.pi / 2))) x =
      (x : GroupLieAlgebra I G) - α x • φ sl2H := by
  let A := LieGroups.lieAdjoint (I := I) (Φ (sl2Rotation (Real.pi / 2)))
  have hdiag : A (φ sl2H) = -(φ sl2H) := by
    have h := rankOne_quarter_lieAdjoint_diagonal Φ hΦ
    dsimp only at h
    change A (mfderiv IS I Φ 1 (sl2TangentLieEquiv.symm sl2H)) =
      -(mfderiv IS I Φ 1 (sl2TangentLieEquiv.symm sl2H)) at h
    rw [hd, sl2TangentLieEquiv.apply_symm_apply] at h
    exact h
  have hker (y : a) (hy : α y = 0) : A y = y := by
    have he : ⁅(y : GroupLieAlgebra I G), φ sl2E⁆ = 0 := by rw [hE, hy, zero_smul]
    have hf : ⁅(y : GroupLieAlgebra I G), φ sl2F⁆ = 0 := by
      have hh := congrArg θ he
      rw [θ.map_lie, map_zero, hθ, ← hφ, sl2NegativeTranspose_E, map_neg,
        neg_lie, lie_neg, neg_neg] at hh
      exact hh
    have hz : ⁅(y : GroupLieAlgebra I G), φ sl2CompactGenerator⁆ = 0 := by
      simp only [sl2CompactGenerator, map_sub, lie_sub, he, hf, sub_zero]
    dsimp only [A]
    rw [map_sl2Rotation_eq_lieGroupExp Φ hΦ, hd, sl2TangentLieEquiv.apply_symm_apply]
    apply lieAdjoint_lieGroupExp_eq_self_of_lie_eq_zero_of_faithful ρ hρ hi
    rw [lie_smul, hz, smul_zero]
  let y : a := x - (α x / 2) • (⟨φ sl2H, hH⟩ : a)
  have hy : α y = 0 := by
    simp only [y, map_sub, map_smul, hαH, smul_eq_mul]
    ring
  have h := hker y hy
  change A ((x : GroupLieAlgebra I G) - (α x / 2) • φ sl2H) =
    (x : GroupLieAlgebra I G) - (α x / 2) • φ sl2H at h
  rw [map_sub, map_smul, hdiag] at h
  have h' := congrArg (fun z : GroupLieAlgebra I G ↦ z - (α x / 2) • φ sl2H) h
  calc
    A x = (A x - (α x / 2) • -(φ sl2H)) - (α x / 2) • φ sl2H := by module
    _ = ((x : GroupLieAlgebra I G) - (α x / 2) • φ sl2H) - (α x / 2) • φ sl2H := h'
    _ = (x : GroupLieAlgebra I G) - α x • φ sl2H := by module

end Linear

end Langlands.RealCoveringGroups
