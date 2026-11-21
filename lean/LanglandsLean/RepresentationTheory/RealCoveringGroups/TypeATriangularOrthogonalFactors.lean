import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGeneralLinearOrthogonal
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalInducingCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASpecialLinearRetraction
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Smooth upper triangular and orthogonal factors for real matrices -/

noncomputable section

open Matrix InnerProductSpace OrderDual
open scoped ContDiff Manifold Matrix.Norms.Operator LieGroup BigOperators

namespace Langlands.RealCoveringGroups

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "M" => Matrix J J ℝ
local notation "GL" => Matrix.GeneralLinearGroup J ℝ
local notation "V" => EuclideanSpace ℝ J
local notation "Iₘ" => 𝓘(ℝ, M)
local notation "Iᵥ" => 𝓘(ℝ, V)

local instance : CompleteSpace M := FiniteDimensional.complete ℝ _

local instance : LocallyFiniteOrderBot Jᵒᵈ where
  finsetIic i := Finset.univ.filter (fun j ↦ j ≤ i)
  finsetIio i := Finset.univ.filter (fun j ↦ j < i)
  finset_mem_Iic _ _ := by simp
  finset_mem_Iio _ _ := by simp

private def reverseRows (g : GL) (i : Jᵒᵈ) : V :=
  (EuclideanSpace.equiv J ℝ).symm ((g : M).row (ofDual i))

private theorem reverseRows_linearIndependent (g : GL) :
    LinearIndependent ℝ (reverseRows g) := by
  have h := Matrix.linearIndependent_rows_of_det_ne_zero (GeneralLinearGroup.det_ne_zero g)
  have h' := h.comp (fun i : Jᵒᵈ ↦ (ofDual i : J)) (fun _ _ h ↦ h)
  exact h'.map' (EuclideanSpace.equiv J ℝ).symm.toLinearMap
    (LinearMap.ker_eq_bot.mpr (EuclideanSpace.equiv J ℝ).symm.injective)

set_option backward.isDefEq.respectTransparency false in
private theorem contMDiff_reverseRows (i : Jᵒᵈ) :
    ContMDiff Iₘ Iᵥ ∞ (fun g : GL ↦ reverseRows g i) := by
  let row : M →L[ℝ] (J → ℝ) :=
    (LinearMap.pi (fun j ↦ Matrix.entryLinearMap ℝ ℝ (ofDual i) j)).toContinuousLinearMap
  let F := (EuclideanSpace.equiv J ℝ).symm.toContinuousLinearMap.comp row
  exact F.contDiff.contMDiff.comp Units.contMDiff_val

set_option backward.isDefEq.respectTransparency false in
private theorem contMDiff_inner_of_typeAFactors {f h : GL → V}
    (hf : ContMDiff Iₘ Iᵥ ∞ f) (hh : ContMDiff Iₘ Iᵥ ∞ h) :
    ContMDiff Iₘ 𝓘(ℝ, ℝ) ∞ (fun g ↦ inner ℝ (f g) (h g)) :=
  (contDiff_inner (𝕜 := ℝ) (E := V) (n := ∞)).contMDiff.comp (hf.prodMk_space hh)

set_option backward.isDefEq.respectTransparency false in
private theorem contMDiff_reverseResidual (i : Jᵒᵈ) :
    ContMDiff Iₘ Iᵥ ∞ (fun g : GL ↦ gramSchmidt ℝ (reverseRows g) i) := by
  classical
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hsum (j : Jᵒᵈ) (hj : j ∈ Finset.Iio i) :
        ContMDiff Iₘ Iᵥ ∞ (fun g : GL ↦
          (inner ℝ (gramSchmidt ℝ (reverseRows g) j) (reverseRows g i) /
              ‖gramSchmidt ℝ (reverseRows g) j‖ ^ 2) • gramSchmidt ℝ (reverseRows g) j) := by
      let r (g : GL) := gramSchmidt ℝ (reverseRows g) j
      have hr : ContMDiff Iₘ Iᵥ ∞ r := ih j (Finset.mem_Iio.mp hj)
      have hp : ContMDiff Iₘ 𝓘(ℝ, ℝ) ∞ (fun g ↦ ‖r g‖ ^ 2) := by
        simp_rw [← real_inner_self_eq_norm_sq]
        exact contMDiff_inner_of_typeAFactors (J := J) hr hr
      have hi : ∀ g, ‖r g‖ ^ 2 ≠ 0 := fun g ↦
        pow_ne_zero _ (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero j (reverseRows_linearIndependent g)))
      have hn := contMDiff_inner_of_typeAFactors (J := J) hr (contMDiff_reverseRows i)
      have hm : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.1 * p.2) := contDiff_mul
      have hc := hm.contMDiff.comp (hn.prodMk_space (hp.inv₀ hi))
      refine (hc.smul hr).congr (fun g ↦ ?_)
      change (inner ℝ (r g) (reverseRows g i) / ‖r g‖ ^ 2) • r g =
        (inner ℝ (r g) (reverseRows g i) * (‖r g‖ ^ 2)⁻¹) • r g
      rw [div_eq_mul_inv]
    exact ((contMDiff_reverseRows i).sub (contMDiff_finsetSum hsum)).congr
      (fun g ↦ eq_sub_iff_add_eq.mpr (gramSchmidt_def'' ℝ (reverseRows g) i).symm)

private def orthogonalRows (g : GL) (i : Jᵒᵈ) : V :=
  gramSchmidtNormed ℝ (reverseRows g) i

set_option backward.isDefEq.respectTransparency false in
private theorem contMDiff_orthogonalRows (i : Jᵒᵈ) :
    ContMDiff Iₘ Iᵥ ∞ (fun g : GL ↦ orthogonalRows g i) := by
  let r (g : GL) := gramSchmidt ℝ (reverseRows g) i
  have hr : ContMDiff Iₘ Iᵥ ∞ r := contMDiff_reverseResidual i
  have hnr (g : GL) : r g ≠ 0 := gramSchmidt_ne_zero i (reverseRows_linearIndependent g)
  have hn : ContMDiff Iₘ 𝓘(ℝ, ℝ) ∞ (fun g : GL ↦ ‖r g‖) := fun g ↦
    (contDiffAt_norm ℝ (hnr g)).contMDiffAt.comp g (hr g)
  change ContMDiff Iₘ Iᵥ ∞ (fun g : GL ↦ ‖r g‖⁻¹ • r g)
  exact (hn.inv₀ (fun g ↦ norm_ne_zero_iff.mpr (hnr g))).smul hr

private def orthogonalMatrix (g : GL) : M :=
  Matrix.of fun i j ↦ orthogonalRows g (toDual i) j

omit [LinearOrder J] in
private theorem inner_euclidean_coords (x y : V) :
    inner ℝ x y = ∑ i : J, x i * y i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', conj_trivial]

private theorem orthogonalMatrix_mem_orthogonal (g : GL) :
    orthogonalMatrix g ∈ Matrix.orthogonalGroup J ℝ := by
  apply (Matrix.mem_orthogonalGroup_iff J ℝ).mpr
  have h := orthonormal_iff_ite.mp (gramSchmidtNormed_orthonormal (reverseRows_linearIndependent g))
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ k : J, orthogonalRows g (toDual i) k * orthogonalRows g (toDual j) k) = _
  rw [← inner_euclidean_coords]
  by_cases hij : i = j
  · subst j
    simpa only [orthogonalRows, if_pos rfl] using h (toDual i) (toDual i)
  · have hd : (toDual i : Jᵒᵈ) ≠ toDual j := hij
    simpa only [orthogonalRows, if_neg hij, if_neg hd] using h (toDual i) (toDual j)

private theorem orthogonalFactor_upper (g : GL) :
    ((g : M) * (orthogonalMatrix g)ᵀ).IsUpperTriangular := by
  intro i j h
  have he : inner ℝ (orthogonalRows g (toDual j)) (reverseRows g (toDual i)) = 0 := by
    have hh : (toDual i : Jᵒᵈ) < toDual j := h
    unfold orthogonalRows gramSchmidtNormed
    rw [inner_smul_left, gramSchmidt_inv_triangular ℝ _ hh, mul_zero]
  change ((g : M) * (orthogonalMatrix g)ᵀ) i j = 0
  rw [Matrix.mul_apply]
  rw [inner_euclidean_coords] at he
  change (∑ k : J, orthogonalRows g (toDual j) k * (g : M) i k) = 0 at he
  change (∑ k : J, (g : M) i k * orthogonalRows g (toDual j) k) = 0
  simpa only [mul_comm ((g : M) i _)] using he

set_option backward.isDefEq.respectTransparency false in
private theorem contMDiff_orthogonalMatrix :
    ContMDiff Iₘ Iₘ ∞ (orthogonalMatrix (J := J)) := by
  have he (i j : J) : ContMDiff Iₘ 𝓘(ℝ, ℝ) ∞ (fun g : GL ↦ orthogonalMatrix g i j) := by
    let F : V →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj j).comp (EuclideanSpace.equiv J ℝ).toContinuousLinearMap
    exact F.contDiff.contMDiff.comp (contMDiff_orthogonalRows (toDual i))
  have hs (i j : J) : ContMDiff Iₘ Iₘ ∞ (fun g : GL ↦ Matrix.single i j (orthogonalMatrix g i j)) := by
    let F : ℝ →L[ℝ] M := (Matrix.singleLinearMap ℝ i j).toContinuousLinearMap
    exact F.contDiff.contMDiff.comp (he i j)
  refine (contMDiff_finsetSum (t := Finset.univ) fun i _ ↦
    contMDiff_finsetSum (t := Finset.univ) fun j _ ↦ hs i j).congr ?_
  exact fun g ↦ Matrix.matrix_eq_sum_single (orthogonalMatrix g)

set_option backward.isDefEq.respectTransparency false in
/-- Smooth upper triangular and orthogonal factors, obtained by reverse
Gram–Schmidt orthonormalization of the rows.

Blueprint: unitary_shimura.type_a_triangular_orthogonal_factors
-/
theorem exists_typeATriangularOrthogonalFactors :
    ∃ b q : GL → GL, ContMDiff Iₘ Iₘ ∞ b ∧ ContMDiff Iₘ Iₘ ∞ q ∧
      ∀ g, b g ∈ typeAUpperTriangularSubgroup J ∧ q g ∈ typeAGeneralLinearOrthogonalSubgroup J ∧
        b g * q g = g := by
  let q (g : GL) : GL := typeAOrthogonalToGeneralLinear J
    ⟨orthogonalMatrix g, orthogonalMatrix_mem_orthogonal g⟩
  let b (g : GL) : GL := g * (q g)⁻¹
  have hq : ContMDiff Iₘ Iₘ ∞ q := by
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    exact contMDiff_orthogonalMatrix
  refine ⟨b, q, contMDiff_id.mul hq.inv, hq, fun g ↦ ⟨?_, ?_, ?_⟩⟩
  · exact orthogonalFactor_upper g
  · exact (mem_typeAGeneralLinearOrthogonalSubgroup _).mpr (orthogonalMatrix_mem_orthogonal g)
  · exact inv_mul_cancel_right g (q g)

end Langlands.RealCoveringGroups
