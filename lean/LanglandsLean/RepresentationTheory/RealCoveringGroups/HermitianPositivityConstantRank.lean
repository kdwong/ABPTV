import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Matrix

/-! # Positivity in continuous Hermitian families of constant rank -/

namespace Langlands.RealCoveringGroups

open Matrix Filter
open scoped ComplexOrder Topology

variable {n : Type*} [Fintype n]

private def realQuadraticValue (A : Matrix n n ℂ) (v : n → ℂ) : ℝ :=
  (star v ⬝ᵥ (A *ᵥ v)).re

private theorem realQuadraticValue_smul (A : Matrix n n ℂ) (c : ℝ) (v : n → ℂ) :
    realQuadraticValue A ((c : ℂ) • v) = c * c * realQuadraticValue A v := by
  simp [realQuadraticValue, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    Complex.mul_re, mul_assoc]

private theorem realQuadraticValue_eq_of_mulVec_eq {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {v w : n → ℂ} (h : A *ᵥ v = A *ᵥ w) :
    realQuadraticValue A v = realQuadraticValue A w := by
  have hsym (x y : n → ℂ) :
      star x ⬝ᵥ (A *ᵥ y) = star (star y ⬝ᵥ (A *ᵥ x)) := by
    rw [← star_dotProduct_star, Matrix.star_mulVec, hA.eq, dotProduct_mulVec, star_star]
  unfold realQuadraticValue
  rw [h, hsym v w, h, ← hsym w w]

private theorem posSemidef_of_positive_on_submodule {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (E : Submodule ℂ (n → ℂ))
    (hdim : Module.finrank ℂ E = A.rank)
    (hpos : ∀ v : E, v ≠ 0 → 0 < realQuadraticValue A v.val) : A.PosSemidef := by
  let f := A.mulVecLin.comp E.subtype
  have hf : Function.Injective f := by
    apply (LinearMap.ker_eq_bot).mp
    apply eq_bot_iff.mpr
    intro v hv
    change A *ᵥ v.val = 0 at hv
    by_contra h
    have hv' : v ≠ 0 := fun hz ↦ h (by simp [hz])
    have hq := hpos v hv'
    simp [realQuadraticValue, hv] at hq
  have hrange : LinearMap.range f = LinearMap.range A.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le (LinearMap.range_comp_le_range _ _)
    rw [LinearMap.finrank_range_of_inj hf, hdim]
    exact le_rfl
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA
  intro v
  have hv : A *ᵥ v ∈ LinearMap.range f := by
    rw [hrange]
    exact ⟨v, rfl⟩
  obtain ⟨w, hw⟩ := hv
  change A *ᵥ w.val = A *ᵥ v at hw
  have hq : 0 ≤ realQuadraticValue A w.val := by
    by_cases hw0 : w = 0
    · simp [realQuadraticValue, hw0]
    · exact (hpos w hw0).le
  refine RCLike.nonneg_iff.mpr ⟨?_, hA.im_star_dotProduct_mulVec_self v⟩
  change 0 ≤ realQuadraticValue A v
  rwa [realQuadraticValue_eq_of_mulVec_eq hA hw.symm]

/-- The positive semidefinite locus of a continuous Hermitian matrix family
of constant rank is both open and closed.

Blueprint: unitary_shimura.hermitian_positivity_constant_rank
-/
theorem isClopen_posSemidef_of_continuous_of_rank_eq {X : Type*} [TopologicalSpace X]
    (A : X → Matrix n n ℂ) (hA : Continuous A) (hh : ∀ x, (A x).IsHermitian)
    (r : ℕ) (hr : ∀ x, (A x).rank = r) :
    IsClopen {x | (A x).PosSemidef} := by
  have hc : Continuous (fun p : X × (n → ℂ) ↦ realQuadraticValue (A p.1) p.2) :=
    Complex.continuous_re.comp (continuous_snd.star.dotProduct
      ((hA.comp continuous_fst).matrix_mulVec continuous_snd))
  constructor
  · have he : {x | (A x).PosSemidef} = ⋂ v : n → ℂ, {x | 0 ≤ realQuadraticValue (A x) v} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun hp v ↦ hp.re_dotProduct_nonneg v, fun hp ↦
        Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hh x) fun v ↦
          RCLike.nonneg_iff.mpr ⟨hp v, (hh x).im_star_dotProduct_mulVec_self v⟩⟩
    rw [he]
    exact isClosed_iInter fun v ↦ isClosed_le continuous_const
      (hc.comp (continuous_id.prodMk continuous_const))
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨E, hE⟩ := (LinearMap.ker (A x).mulVecLin).exists_isCompl
    have hdim : Module.finrank ℂ E = (A x).rank := by
      have ha := Submodule.finrank_add_eq_of_isCompl hE.symm
      have hb := (A x).mulVecLin.finrank_range_add_finrank_ker
      exact Nat.add_right_cancel (ha.trans hb.symm)
    have hpos (v : E) (hv : v ≠ 0) : 0 < realQuadraticValue (A x) v.val := by
      have hp : (A x).PosSemidef := hx
      apply lt_of_le_of_ne (hp.re_dotProduct_nonneg v.val)
      intro h
      have hz : star v.val ⬝ᵥ ((A x) *ᵥ v.val) = 0 := by
        apply Complex.ext
        · exact h.symm
        · exact (hh x).im_star_dotProduct_mulVec_self v.val
      have hk : v.val ∈ LinearMap.ker (A x).mulVecLin := hp.dotProduct_mulVec_zero_iff _ |>.mp hz
      exact hv (Subtype.ext (Submodule.disjoint_def.mp hE.disjoint v.val hk v.property))
    let _ : ProperSpace E := FiniteDimensional.proper ℂ E
    have hunit : ∀ᶠ y in 𝓝 x, ∀ v ∈ Metric.sphere (0 : E) 1,
        0 < realQuadraticValue (A y) v.val := by
      apply (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually
      intro v hv
      have hv0 : v ≠ 0 := by
        rintro rfl
        simp at hv
      have hce : Continuous (fun p : X × E ↦ realQuadraticValue (A p.1) p.2.val) :=
        hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      exact continuousAt_const.eventually_lt hce.continuousAt (hpos v hv0)
    filter_upwards [hunit] with y hy
    apply posSemidef_of_positive_on_submodule (hh y) E (by rw [hdim, hr x, hr y])
    intro v hv
    let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
    let w := NormedSpace.normalize v
    have hw : w ∈ Metric.sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      exact NormedSpace.norm_normalize hv
    have hs : (‖v‖ : ℂ) • w.val = v.val := by
      exact congrArg Subtype.val (NormedSpace.norm_smul_normalize v)
    rw [← hs, realQuadraticValue_smul]
    exact mul_pos (mul_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hv)) (hy w hw)

/-- Positivity at one parameter of a continuous Hermitian family of constant
rank implies positivity throughout a preconnected parameter space.

Blueprint: unitary_shimura.hermitian_positivity_constant_rank
-/
theorem posSemidef_of_continuous_of_rank_eq {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] (A : X → Matrix n n ℂ) (hA : Continuous A)
    (hh : ∀ x, (A x).IsHermitian) (r : ℕ) (hr : ∀ x, (A x).rank = r)
    {x₀ : X} (hx₀ : (A x₀).PosSemidef) (x : X) : (A x).PosSemidef := by
  have h := (isClopen_posSemidef_of_continuous_of_rank_eq A hA hh r hr).eq_univ ⟨x₀, hx₀⟩
  change x ∈ {x | (A x).PosSemidef}
  rw [h]
  exact Set.mem_univ x

end Langlands.RealCoveringGroups
