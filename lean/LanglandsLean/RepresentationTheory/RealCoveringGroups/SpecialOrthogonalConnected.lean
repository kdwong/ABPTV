import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.List.Induction
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Instances.Matrix

/-! # Path connectedness of the real special orthogonal group

Home node: unitary_shimura.special_orthogonal_connected.
-/

noncomputable section

open Matrix
open scoped InnerProductSpace

namespace Langlands.RealCoveringGroups

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "E" => EuclideanSpace ℝ J
local notation "B" => (OrthonormalBasis.toBasis (EuclideanSpace.basisFun J ℝ))
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ

private def orthogonalIsometryMatrix : (E ≃ₗᵢ[ℝ] E) →* Matrix J J ℝ where
  toFun f := LinearMap.toMatrix B B f.toLinearEquiv.toLinearMap
  map_one' := LinearMap.toMatrix_id B
  map_mul' f g := by
    change LinearMap.toMatrix B B (f.toLinearEquiv.toLinearMap.comp g.toLinearEquiv.toLinearMap) = _
    exact LinearMap.toMatrix_comp B B B _ _

private theorem orthogonalIsometryMatrix_mem_orthogonal (f : E ≃ₗᵢ[ℝ] E) :
    orthogonalIsometryMatrix f ∈ Matrix.orthogonalGroup J ℝ :=
  f.toMatrix_mem_unitaryGroup (EuclideanSpace.basisFun J ℝ) (EuclideanSpace.basisFun J ℝ)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_isometry_of_specialOrthogonal (g : SO) :
    ∃ f : E ≃ₗᵢ[ℝ] E, orthogonalIsometryMatrix f = g.val := by
  let T := Matrix.toLinAlgEquiv B
  let f := T g.val
  let h := T (g⁻¹ : SO).val
  have hfg : g.val * (g⁻¹ : SO).val = 1 := congrArg Subtype.val (mul_inv_cancel g)
  have hgf : (g⁻¹ : SO).val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
  let F : E ≃ₗ[ℝ] E := LinearEquiv.ofLinearMap f h
    (show f * h = 1 by dsimp only [f, h]; rw [← map_mul, hfg, map_one])
    (show h * f = 1 by dsimp only [f, h]; rw [← map_mul, hgf, map_one])
  have hf (x : E) : WithLp.ofLp (f x) = g.val *ᵥ WithLp.ofLp x := by
    change WithLp.ofLp (Matrix.toLin B B g.val x) = _
    rw [← Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.ofLp_toLpLin 2 2 g.val x
  have hg : g.valᵀ * g.val = 1 := (Matrix.mem_orthogonalGroup_iff' J ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp g.property).1
  have hinner (x y : E) : ⟪f x, f y⟫_ℝ = ⟪x, y⟫_ℝ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hf]
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hg,
      Matrix.vecMul_one]
  let f₀ : E ≃ₗᵢ[ℝ] E := ⟨F, (LinearMap.norm_map_iff_inner_map_map f).mpr hinner⟩
  refine ⟨f₀, ?_⟩
  change LinearMap.toMatrix B B (Matrix.toLinAlgEquiv B g.val) = g.val
  exact LinearMap.toMatrix_toLin B B g.val

private def euclideanReflection (v : E) : E ≃ₗᵢ[ℝ] E :=
  (ℝ ∙ v)ᗮ.reflection

private def reflectionMatrix (v : E) : Matrix J J ℝ :=
  orthogonalIsometryMatrix (euclideanReflection v)

private theorem reflectionMatrix_det (v : E) (hv : v ≠ 0) :
    (reflectionMatrix v).det = -1 := by
  change Matrix.det (LinearMap.toMatrix B B ((ℝ ∙ v)ᗮ.reflection.toLinearEquiv.toLinearMap)) = -1
  rw [LinearMap.det_toMatrix, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton hv, pow_one]

private theorem reflectionMatrix_zero : reflectionMatrix (0 : E) = 1 := by
  have he : euclideanReflection (0 : E) = 1 := by
    apply LinearIsometryEquiv.ext
    intro x
    rw [euclideanReflection, Submodule.reflection_orthogonal_apply,
      Submodule.reflection_singleton_apply]
    simp
  rw [reflectionMatrix, he, map_one]

private theorem reflectionMatrix_mul_self (v : E) :
    reflectionMatrix v * reflectionMatrix v = 1 := by
  rw [reflectionMatrix, ← map_mul, euclideanReflection, Submodule.reflection_mul_reflection, map_one]

private theorem reflectionMatrix_entry (v : E) (i j : J) :
    reflectionMatrix v i j = (B).coord i (B j) -
      2 * (⟪v, B j⟫_ℝ / ‖v‖ ^ 2) * (B).coord i v := by
  change LinearMap.toMatrix B B (euclideanReflection v).toLinearMap i j = _
  rw [LinearMap.toMatrix_apply]
  change (B).coord i (euclideanReflection v (B j)) = _
  rw [euclideanReflection, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp [map_sub, map_smul, two_smul]
  ring

private theorem reflectionMatrix_neg (v : E) : reflectionMatrix (-v) = reflectionMatrix v := by
  ext i j
  rw [reflectionMatrix_entry, reflectionMatrix_entry]
  simp only [inner_neg_left, norm_neg, map_neg, neg_div, mul_neg, neg_mul, neg_neg]

private theorem continuous_reflectionMatrix_along {X : Type*} [TopologicalSpace X]
    (f : X → E) (hf : Continuous f) (hne : ∀ x, f x ≠ 0) :
    Continuous (fun x ↦ reflectionMatrix (f x)) := by
  apply continuous_matrix
  intro i j
  simp only [reflectionMatrix_entry]
  have hinner : Continuous (fun x : X ↦ ⟪f x, B j⟫_ℝ) :=
    continuous_inner.comp (hf.prodMk continuous_const)
  have hcoord : Continuous (fun x : X ↦ (B).coord i (f x)) :=
    ((B).coord i).continuous_of_finiteDimensional.comp hf
  exact continuous_const.sub
    ((continuous_const.mul (hinner.div (hf.norm.pow 2) fun x ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (hne x)))).mul
      hcoord)

private def reflectionPair (v w : E) (hv : v ≠ 0) (hw : w ≠ 0) : SO :=
  ⟨reflectionMatrix v * reflectionMatrix w, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.orthogonalGroup J ℝ).mul_mem
      (orthogonalIsometryMatrix_mem_orthogonal (euclideanReflection v))
      (orthogonalIsometryMatrix_mem_orthogonal (euclideanReflection w)), by
        rw [Matrix.det_mul, reflectionMatrix_det v hv, reflectionMatrix_det w hw]
        norm_num⟩⟩

private theorem joined_reflectionPair_of_inner_nonneg (v w : E) (hv : v ≠ 0) (hw : w ≠ 0)
    (h : 0 ≤ ⟪v, w⟫_ℝ) : Joined (1 : SO) (reflectionPair v w hv hw) := by
  let c (t : unitInterval) : E := (1 - t.val) • v + t.val • w
  have hc : Continuous c :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  have hne (t : unitInterval) : c t ≠ 0 := by
    by_cases ht : t.val = 1
    · simpa [c, ht] using hw
    · have ht₁ : 0 < 1 - t.val := sub_pos.mpr (lt_of_le_of_ne t.property.2 ht)
      have hpos : 0 < ⟪v, c t⟫_ℝ := by
        change 0 < ⟪v, (1 - t.val) • v + t.val • w⟫_ℝ
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        exact add_pos_of_pos_of_nonneg (mul_pos ht₁ (real_inner_self_pos.mpr hv))
          (mul_nonneg t.property.1 h)
      intro hz
      simp [hz] at hpos
  let γ (t : unitInterval) := reflectionPair v (c t) hv (hne t)
  refine ⟨{ toFun := γ
            continuous_toFun := ?_
            source' := ?_
            target' := ?_ }⟩
  · apply Continuous.subtype_mk
    exact continuous_const.mul (continuous_reflectionMatrix_along c hc hne)
  · apply Subtype.ext
    change reflectionMatrix v * reflectionMatrix (c 0) = 1
    have hc₀ : c 0 = v := by simp [c]
    rw [hc₀, reflectionMatrix_mul_self]
  · apply Subtype.ext
    change reflectionMatrix v * reflectionMatrix (c 1) = reflectionMatrix v * reflectionMatrix w
    have hc₁ : c 1 = w := by simp [c]
    rw [hc₁]

private theorem joined_reflectionPair (v w : E) (hv : v ≠ 0) (hw : w ≠ 0) :
    Joined (1 : SO) (reflectionPair v w hv hw) := by
  by_cases h : 0 ≤ ⟪v, w⟫_ℝ
  · exact joined_reflectionPair_of_inner_nonneg v w hv hw h
  · have hn : 0 ≤ ⟪v, -w⟫_ℝ := by simpa only [inner_neg_right, neg_nonneg] using le_of_not_ge h
    have hp := joined_reflectionPair_of_inner_nonneg v (-w) hv (neg_ne_zero.mpr hw) hn
    have he : reflectionPair v (-w) hv (neg_ne_zero.mpr hw) = reflectionPair v w hv hw := by
      apply Subtype.ext
      change reflectionMatrix v * reflectionMatrix (-w) = reflectionMatrix v * reflectionMatrix w
      rw [reflectionMatrix_neg]
    exact he ▸ hp

set_option backward.isDefEq.respectTransparency false in
private theorem joined_of_reflectionWord (l : List E) (g : SO)
    (hg : g.val = (l.map reflectionMatrix).prod) : Joined (1 : SO) g := by
  induction l using List.twoStepInduction generalizing g with
  | nil =>
    have he : g = 1 := Subtype.ext hg
    rw [he]
  | singleton v =>
    by_cases hv : v = 0
    · have he : g = 1 := Subtype.ext (by simpa [hv, reflectionMatrix_zero] using hg)
      rw [he]
    · have hd := congrArg Matrix.det hg
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hd
      rw [(Matrix.mem_specialOrthogonalGroup_iff.mp g.property).2, reflectionMatrix_det v hv] at hd
      norm_num at hd
  | cons_cons v w l ih ih₁ =>
    by_cases hv : v = 0
    · apply ih₁ w g
      simpa only [List.map_cons, List.prod_cons, hv, reflectionMatrix_zero, one_mul] using hg
    by_cases hw : w = 0
    · apply ih₁ v g
      simpa only [List.map_cons, List.prod_cons, hw, reflectionMatrix_zero, one_mul] using hg
    let p := reflectionPair v w hv hw
    let q := p⁻¹ * g
    have hp : p.val = reflectionMatrix v * reflectionMatrix w := rfl
    have hi : (p⁻¹ : SO).val * p.val = 1 := congrArg Subtype.val (inv_mul_cancel p)
    have hq : q.val = (l.map reflectionMatrix).prod := by
      change (p⁻¹ : SO).val * g.val = _
      rw [hg, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
        ← mul_assoc (reflectionMatrix v), ← hp,
        ← mul_assoc, hi, one_mul]
    have h := (joined_reflectionPair v w hv hw).mul (ih q hq)
    change Joined (1 * 1 : SO) (p * q) at h
    simpa only [one_mul, q, mul_inv_cancel_left] using h

/-- The real special orthogonal group is path connected in its matrix topology.

Blueprint: unitary_shimura.special_orthogonal_connected
-/
theorem pathConnectedSpace_standardSpecialOrthogonal : PathConnectedSpace ↥SO := by
  have h (g : SO) : Joined (1 : SO) g := by
    obtain ⟨f, hf⟩ := exists_isometry_of_specialOrthogonal g
    obtain ⟨l, _, hl⟩ := f.reflections_generate_dim
    apply joined_of_reflectionWord l g
    rw [← hf, hl, map_list_prod, List.map_map]
    rfl
  exact ⟨⟨1⟩, fun g h' ↦ (h g).symm.trans (h h')⟩

end Langlands.RealCoveringGroups
