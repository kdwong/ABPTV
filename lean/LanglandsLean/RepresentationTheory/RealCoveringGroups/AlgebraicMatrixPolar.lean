import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupPointTopology
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DiagonalExponentialTorus
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringCartanRetraction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Notation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Ring.Units

/-! # Positive square roots in a closed real algebraic matrix group -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite Matrix TauCeti Topology
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj MatrixOrder Matrix.Norms.L2Operator Topology

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

local notation "RR" => CommRingCat.of ℝ
local notation "SR" => specOver ℝ ℝ

abbrev polarOver := fun X ↦ @RealGroupPoints.over X
abbrev polarGroup := fun X ↦ @RealGroupPoints.groupObject X
abbrev polarTopology := fun X ↦ @RealGroupPoints.topology X
attribute [local instance] polarOver polarGroup polarTopology

private theorem matrix_sqrt_eq_cfc_real {n : ℕ} (a : Matrix (Fin n) (Fin n) ℝ)
    (ha : 0 ≤ a) : CFC.sqrt a = cfc Real.sqrt a := by
  have hf : (fun x : ℝ ↦ (NNReal.sqrt x.toNNReal : ℝ)) = Real.sqrt := by
    funext x
    rw [Real.coe_sqrt, Real.coe_toNNReal']
    by_cases hx : x ≤ 0
    · rw [max_eq_right hx, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos hx]
    · rw [max_eq_left (le_of_lt (lt_of_not_ge hx))]
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ _ ha, hf]

theorem continuous_matrix_sqrt_comp {n : ℕ} {X : Type*} [TopologicalSpace X]
    (a : X → Matrix (Fin n) (Fin n) ℝ) (ha : Continuous a) (hpos : ∀ x, 0 ≤ a x) :
    Continuous (fun x ↦ CFC.sqrt (a x)) := by
  simp_rw [matrix_sqrt_eq_cfc_real _ (hpos _)]
  apply continuous_iff_continuousAt.mpr
  intro x
  let A := Matrix (Fin n) (Fin n) ℝ
  let R := ‖a x‖ * ‖(1 : A)‖ + 1
  have hnear : ∀ᶠ y in 𝓝 x, ‖a y‖ * ‖(1 : A)‖ < R :=
    (ha.norm.mul continuous_const).continuousAt.eventually_lt_const (lt_add_one _)
  refine ha.continuousAt.cfc (isCompact_closedBall (0 : ℝ) R) Real.sqrt ?_
    (Filter.Eventually.of_forall fun y ↦ (hpos y).posSemidef.isHermitian)
    Real.continuous_sqrt.continuousOn
  filter_upwards [hnear] with y hy
  exact (spectrum.subset_closedBall_norm_mul (a y)).trans (Metric.closedBall_subset_closedBall hy.le)

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The positive square root of a positive definite real point of a closed
algebraic matrix group belongs to the identity component.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem exists_realPoint_posDef_sqrt_mem_connectedComponent {n : ℕ}
    (G : Grp (Over (Spec RR))) (i : G ⟶ GeneralLinear.groupScheme ℝ n)
    [IsClosedImmersion i.hom.hom.left] (x : SR ⟶ G.X)
    (hx : (generalLinearRealPointHom G.X.left n i x : Matrix (Fin n) (Fin n) ℝ).PosDef) :
    ∃ y : SR ⟶ G.X, y ∈ connectedComponent (1 : SR ⟶ G.X) ∧
      (generalLinearRealPointHom G.X.left n i y : Matrix (Fin n) (Fin n) ℝ) =
        CFC.sqrt (generalLinearRealPointHom G.X.left n i x : Matrix (Fin n) (Fin n) ℝ) := by
  classical
  let A := Matrix (Fin n) (Fin n) ℝ
  let L := GeneralLinear.groupScheme ℝ n
  let q : (SR ⟶ L.X) ≃* Aˣ := GeneralLinear.schemePointsMulEquiv n ℝ
  let eig (a : Fin n) := hx.isHermitian.eigenvalues a
  have heig (a : Fin n) : 0 < eig a := hx.eigenvalues_pos a
  let U : Aˣ := Unitary.toUnits hx.isHermitian.eigenvectorUnitary
  let p₀ : points ℝ L.X.left ℝ := q.symm U⁻¹
  let e : L ≅ L := conjugationIsoByRealPoint L.X.left p₀
  let j := i ≫ e.hom
  let : IsIso e.hom.hom.hom.left :=
    inferInstanceAs (IsIso (((Grp.forget (Over (Spec RR))) ⋙ Over.forget (Spec RR)).map e.hom))
  let : IsClosedImmersion j.hom.hom.left := by
    change IsClosedImmersion (i.hom.hom.left ≫ e.hom.hom.hom.left)
    infer_instance
  have hj (g : SR ⟶ G.X) :
      q (g ≫ j.hom.hom) = U⁻¹ * q (g ≫ i.hom.hom) * U := by
    have hp₀ : q p₀ = U⁻¹ := q.apply_symm_apply _
    calc
      _ = q ((g ≫ i.hom.hom) ≫ conjugationByRealPoint L.X.left p₀) :=
        congrArg q (Category.assoc _ _ _).symm
      _ = q (MulAut.conj p₀ (g ≫ i.hom.hom)) :=
        congrArg q (realPoint_comp_conjugationByRealPoint L.X.left p₀ (g ≫ i.hom.hom))
      _ = _ := by simp only [MulAut.conj_apply, map_mul, map_inv, hp₀, inv_inv]
  have hdiag : (q (x ≫ j.hom.hom) : A) = diagonal eig := by
    rw [hj x]
    exact hx.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  let v (a : Fin n) : ℝˣ := Units.mk0 (eig a) (heig a).ne'
  let d : (Fin n → ℝˣ) →* Aˣ :=
    (Units.map (Matrix.diagonalRingHom (Fin n) ℝ).toMonoidHom).comp
      (MulEquiv.piUnits.symm.toMonoidHom)
  have hd (w : Fin n → ℝˣ) : (d w : A) = diagonal (fun a ↦ (w a : ℝ)) := rfl
  have hv : q (x ≫ j.hom.hom) = d v := Units.ext hdiag
  have hpow (z : ℤ) : (q ((x ^ z) ≫ j.hom.hom) : A) =
      diagonal (fun a ↦ Real.exp ((z : ℝ) * Real.log (eig a))) := by
    change (generalLinearRealPointHom G.X.left n j (x ^ z) : A) = _
    rw [map_zpow]
    change ((q (x ≫ j.hom.hom)) ^ z : Aˣ).val = _
    rw [hv, ← map_zpow, hd]
    congr 1
    funext a
    change (↑(v a ^ z) : ℝ) = _
    have he : Real.exp ((z : ℝ) * Real.log (eig a)) = Real.exp (Real.log (eig a)) ^ z := by
      exact_mod_cast (Complex.exp_int_mul (↑(Real.log (eig a)) : ℂ) z)
    rw [Units.val_zpow_eq_zpow_val, he, Real.exp_log (heig a)]
    rfl
  choose y hy using fun t ↦ exists_realPoint_of_diagonalExponential_of_integerPoints G j
    (fun a ↦ Real.log (eig a)) (fun z ↦ x ^ z) hpow t
  have hy' (t : ℝ) : q (y t ≫ i.hom.hom) = U * q (y t ≫ j.hom.hom) * U⁻¹ := by
    rw [hj (y t)]
    group
  have hyr (t : ℝ) : (q (y t ≫ i.hom.hom) : A) =
      (U : A) * diagonal (fun a ↦ Real.exp (t * Real.log (eig a))) * (↑U⁻¹ : A) := by
    have hyt : (q (y t ≫ j.hom.hom) : A) = diagonal (fun a ↦ Real.exp (t * Real.log (eig a))) := hy t
    rw [hy', Units.val_mul, Units.val_mul, hyt]
  let : IsAffine G.X.left := isAffine_of_isAffineHom i.hom.hom.left
  let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
  have hr := (Units.isOpenEmbedding_val (R := A)).isEmbedding.comp
    (isClosedEmbedding_generalLinearRealPointHom G.X.left n i).isEmbedding
  have hycont : Continuous y := hr.continuous_iff.mpr (by
    change Continuous (fun t ↦ (q (y t ≫ i.hom.hom) : A))
    simp only [hyr]
    exact (continuous_const.mul ((continuous_pi fun a ↦
      Real.continuous_exp.comp (continuous_id.mul_const (Real.log (eig a)))).matrix_diagonal)).mul
        continuous_const)
  have hy0 : y 0 = 1 := by
    apply hr.injective
    change (q (y 0 ≫ i.hom.hom) : A) = (generalLinearRealPointHom G.X.left n i 1 : A)
    rw [hyr, map_one, Units.val_one]
    simp only [zero_mul, Real.exp_zero, diagonal_one, mul_one, ← Units.val_mul, mul_inv_cancel,
      Units.val_one]
  have hycomp : y (1 / 2) ∈ connectedComponent (1 : SR ⟶ G.X) := by
    have h : (1 / 2 : ℝ) ∈ connectedComponent (0 : ℝ) := by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact Set.mem_univ _
    simpa only [hy0] using hycont.mapsTo_connectedComponent 0 h
  have hsqrt (a : Fin n) : Real.exp ((1 / 2 : ℝ) * Real.log (eig a)) = Real.sqrt (eig a) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (heig a), mul_comm]
  refine ⟨y (1 / 2), hycomp, ?_⟩
  change (q (y (1 / 2) ≫ i.hom.hom) : A) = CFC.sqrt (q (x ≫ i.hom.hom) : A)
  rw [hy']
  change (U * q (y (1 / 2) ≫ j.hom.hom) * U⁻¹ : Aˣ).val =
    CFC.sqrt (generalLinearRealPointHom G.X.left n i x : A)
  rw [matrix_sqrt_eq_cfc_real _ hx.posSemidef.nonneg, hx.isHermitian.cfc_eq]
  have hyq : (q (y (1 / 2) ≫ j.hom.hom) : A) =
      diagonal (fun a ↦ Real.exp ((1 / 2 : ℝ) * Real.log (eig a))) := hy (1 / 2)
  simp only [Units.val_mul, hyq, hsqrt, IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    RCLike.ofReal_real_eq_id]
  rfl

/-- Positive square roots remain in the original algebraic group. -/
theorem exists_realPoint_posDef_sqrt {n : ℕ}
    (G : Grp (Over (Spec RR))) (i : G ⟶ GeneralLinear.groupScheme ℝ n)
    [IsClosedImmersion i.hom.hom.left] (x : SR ⟶ G.X)
    (hx : (generalLinearRealPointHom G.X.left n i x : Matrix (Fin n) (Fin n) ℝ).PosDef) :
    ∃ y : SR ⟶ G.X, (generalLinearRealPointHom G.X.left n i y : Matrix (Fin n) (Fin n) ℝ) =
      CFC.sqrt (generalLinearRealPointHom G.X.left n i x : Matrix (Fin n) (Fin n) ℝ) := by
  obtain ⟨y, _, hy⟩ := exists_realPoint_posDef_sqrt_mem_connectedComponent G i x hx
  exact ⟨y, hy⟩

set_option backward.isDefEq.respectTransparency false in
/-- Positive square roots in a faithful matrix realization give a continuous
square polar factor. Any predicate satisfied by the chosen roots is retained. -/
theorem exists_squarePolarFactor_of_positive_roots {n : ℕ} {Γ : Type*}
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (r : Γ →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hr : IsEmbedding (fun x ↦ (r x : Matrix (Fin n) (Fin n) ℝ)))
    (θ : MulAut Γ) (hθ : ∀ x, (r (θ x)⁻¹ : Matrix (Fin n) (Fin n) ℝ) = star (r x : _))
    (P : Γ → Prop)
    (hroot : ∀ x, (r x : Matrix (Fin n) (Fin n) ℝ).PosDef →
      ∃ y, P y ∧ (r y : Matrix (Fin n) (Fin n) ℝ) =
        CFC.sqrt (r x : Matrix (Fin n) (Fin n) ℝ)) :
    ∃ d : Γ → Γ, Continuous d ∧ (∀ x, 0 ≤ (r (d x) : Matrix (Fin n) (Fin n) ℝ)) ∧
      (∀ x, P (d x)) ∧ (∀ x, x * (d x ^ 2)⁻¹ ∈ cartanFixedSubgroup θ) ∧
      ∀ x ∈ cartanFixedSubgroup θ, d x = 1 := by
  let A := Matrix (Fin n) (Fin n) ℝ
  let a (x : Γ) := (θ x)⁻¹ * x
  have hr' : Function.Injective r := fun x y h ↦ hr.injective (congrArg Units.val h)
  have hΘ (x : Γ) : r (θ x)⁻¹ = star (r x) := Units.ext (hθ x)
  have ha (x : Γ) : r (a x) = star (r x) * r x := by rw [map_mul, hΘ]
  have haPos (x : Γ) : (r (a x) : A).PosDef := by
    have h : (r (a x) : A).PosSemidef := by
      rw [ha]; exact Matrix.posSemidef_conjTranspose_mul_self (r x : A)
    exact h.posDef_iff_isUnit.mpr (r (a x)).isUnit
  choose b _ hb using fun x ↦ hroot (a x) (haPos x)
  have hbPos (x : Γ) : (r (b x) : A).PosDef := by
    have h : (r (b x) : A).PosSemidef := by rw [hb]; exact (CFC.sqrt_nonneg _).posSemidef
    exact h.posDef_iff_isUnit.mpr (r (b x)).isUnit
  choose d hdP hd using fun x ↦ hroot (b x) (hbPos x)
  have hca : Continuous (fun x ↦ (r (a x) : A)) := by
    exact (hr.continuous.star.mul hr.continuous).congr
      (fun x ↦ (congrArg Units.val (ha x)).symm)
  have hcb : Continuous (fun x ↦ (r (b x) : A)) := by
    simp_rw [hb]; exact continuous_matrix_sqrt_comp _ hca (fun x ↦ (haPos x).posSemidef.nonneg)
  have hcd : Continuous d := hr.continuous_iff.mpr (by
    change Continuous (fun x ↦ (r (d x) : A))
    simp_rw [hd]; exact continuous_matrix_sqrt_comp _ hcb (fun x ↦ (hbPos x).posSemidef.nonneg))
  have hdSq (x : Γ) : d x ^ 2 = b x := by
    apply hr.injective
    change (r (d x ^ 2) : A) = (r (b x) : A)
    rw [map_pow, Units.val_pow_eq_pow_val, hd, CFC.sq_sqrt _ (hbPos x).posSemidef.nonneg]
  refine ⟨d, hcd, fun x ↦ by rw [hd]; exact CFC.sqrt_nonneg _, hdP, ?_, ?_⟩
  · intro x; rw [hdSq]
    let k := x * (b x)⁻¹
    have hstar : star (r (b x)) = r (b x) := Units.ext (hbPos x).isHermitian.eq
    have hbSq : r (b x) ^ 2 = r (a x) := Units.ext (by
      rw [Units.val_pow_eq_pow_val, hb, CFC.sq_sqrt _ (haPos x).posSemidef.nonneg])
    have hunit : star (r k) * r k = 1 := by
      calc
        _ = (r (b x))⁻¹ * (star (r x) * r x) * (r (b x))⁻¹ := by
          simp only [k, map_mul, map_inv, star_mul, star_inv, hstar, mul_assoc]
        _ = 1 := by rw [← ha, ← hbSq]; group
    apply (mem_cartanFixedSubgroup θ k).mpr
    apply inv_injective; apply hr'
    rw [hΘ, map_inv]
    exact eq_inv_of_mul_eq_one_left hunit
  · intro x hx
    have ha₁ : a x = 1 := by
      change (θ x)⁻¹ * x = 1
      rw [(mem_cartanFixedSubgroup θ x).mp hx, inv_mul_cancel]
    have hb₁ : b x = 1 := hr.injective (by simp only [hb, ha₁, map_one, Units.val_one, CFC.sqrt_one])
    exact hr.injective (by simp only [hd, hb₁, map_one, Units.val_one, CFC.sqrt_one])

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_continuous_square_polar_factor {n : ℕ}
    (G : Grp (Over (Spec RR))) [IsAffine G.X.left]
    (i : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion i.hom.hom.left]
    (θ : MulAut (SR ⟶ G.X))
    (hθ : ∀ x : SR ⟶ G.X,
      (generalLinearRealPointHom G.X.left n i (θ x)⁻¹ : Matrix (Fin n) (Fin n) ℝ) =
        star (generalLinearRealPointHom G.X.left n i x : Matrix (Fin n) (Fin n) ℝ)) :
    ∃ d : (SR ⟶ G.X) → (SR ⟶ G.X), Continuous d ∧
      (∀ x, d x ∈ connectedComponent (1 : SR ⟶ G.X)) ∧
      (∀ x, x * (d x ^ 2)⁻¹ ∈ cartanFixedSubgroup θ) ∧
      ∀ x ∈ cartanFixedSubgroup θ, d x = 1 := by
  letI : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
  letI : IsTopologicalGroup (points ℝ G.X.left ℝ) := realPoints_isTopologicalGroup (G := G.X.left)
  let r := generalLinearRealPointHom G.X.left n i
  have hr := (Units.isOpenEmbedding_val (R := Matrix (Fin n) (Fin n) ℝ)).isEmbedding.comp
    (isClosedEmbedding_generalLinearRealPointHom G.X.left n i).isEmbedding
  obtain ⟨d, hd, _, hcomp, hpolar, hfix⟩ := exists_squarePolarFactor_of_positive_roots r hr θ hθ
    (fun x ↦ x ∈ connectedComponent (1 : SR ⟶ G.X))
    (fun x hx ↦ exists_realPoint_posDef_sqrt_mem_connectedComponent G i x hx)
  exact ⟨d, hd, hcomp, hpolar, hfix⟩

/-- In a faithful algebraic matrix realization of the Cartan involution,
the original compact subgroup has connected inverse image in a connected
double cover.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem connectedSpace_preimage_cartanFixedSubgroup_of_algebraic_matrix {n : ℕ}
    (G : Grp (Over (Spec RR))) [IsAffine G.X.left]
    (i : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion i.hom.hom.left]
    (θ : MulAut (SR ⟶ G.X))
    (hθ : ∀ x : SR ⟶ G.X,
      (generalLinearRealPointHom G.X.left n i (θ x)⁻¹ : Matrix (Fin n) (Fin n) ℝ) =
        star (generalLinearRealPointHom G.X.left n i x : Matrix (Fin n) (Fin n) ℝ))
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [ConnectedSpace E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (SR ⟶ G.X) E)
    (hp : IsCoveringMap (C.proj : E → (SR ⟶ G.X))) :
    ConnectedSpace (C.preimage (cartanFixedSubgroup θ)) := by
  obtain ⟨d, hd, _, hpolar, hK⟩ := exists_continuous_square_polar_factor G i θ hθ
  exact connectedSpace_cover_preimage_of_square_polar_factor C hp
    (cartanFixedSubgroup θ) d hd hpolar hK

/-- Every component meets the original compact fixed subgroup. The
intersection of this subgroup with the ambient identity component is
its own identity component.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem cartanFixedSubgroup_connectedComponent_of_algebraic_matrix {n : ℕ}
    (G : Grp (Over (Spec RR))) [IsAffine G.X.left]
    (i : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion i.hom.hom.left]
    (θ : MulAut (SR ⟶ G.X))
    (hθ : ∀ x : SR ⟶ G.X,
      (generalLinearRealPointHom G.X.left n i (θ x)⁻¹ : Matrix (Fin n) (Fin n) ℝ) =
        star (generalLinearRealPointHom G.X.left n i x : Matrix (Fin n) (Fin n) ℝ)) :
    (∀ x : SR ⟶ G.X, ∃ k : cartanFixedSubgroup θ,
      (k : SR ⟶ G.X) ∈ connectedComponent x) ∧
    ∀ k : cartanFixedSubgroup θ,
      (k : SR ⟶ G.X) ∈ connectedComponent (1 : SR ⟶ G.X) ↔
        k ∈ connectedComponent (1 : cartanFixedSubgroup θ) := by
  let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
  let : IsTopologicalGroup (SR ⟶ G.X) := realPoints_isTopologicalGroup (G := G.X.left)
  obtain ⟨d, hd, hd₀, hpolar, hK⟩ := exists_continuous_square_polar_factor G i θ hθ
  let r (x : SR ⟶ G.X) : cartanFixedSubgroup θ := ⟨x * (d x ^ 2)⁻¹, hpolar x⟩
  have hr : Continuous r := (continuous_id.mul ((hd.pow 2).inv)).subtype_mk _
  have hrK (k : cartanFixedSubgroup θ) : r k = k := by
    apply Subtype.ext
    change (k : SR ⟶ G.X) * (d k ^ 2)⁻¹ = k
    rw [hK _ k.property, one_pow, inv_one, mul_one]
  constructor
  · intro x
    refine ⟨r x, ?_⟩
    have h : (d x ^ 2)⁻¹ ∈ connectedComponent (1 : SR ⟶ G.X) :=
      inv_mem_connectedComponent_one (by rw [pow_two]; exact mul_mem_connectedComponent_one (hd₀ x) (hd₀ x))
    have hmul : Continuous (fun y : SR ⟶ G.X ↦ x * y) := continuous_const.mul continuous_id
    have hh := hmul.mapsTo_connectedComponent 1 h
    simpa only [mul_one] using hh
  · intro k
    constructor
    · intro h
      have hk := hr.mapsTo_connectedComponent 1 h
      rw [show r 1 = 1 from hrK 1, hrK k] at hk
      exact hk
    · intro h
      exact continuous_subtype_val.mapsTo_connectedComponent 1 h

end Langlands.RealCoveringGroups
