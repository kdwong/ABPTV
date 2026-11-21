import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.CliffordTwistedCenter
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinReflectionAction
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinVectorAction
import Mathlib.LinearAlgebra.QuadraticForm.Radical

/-!
# The normalizer description of the existing spin group

The home node is `classical_and_exceptional_groups.spin_normalizer_comparison`,
in `AlgebraicGroups.ClassicalAndExceptionalGroups`. The quadratic module is finite dimensional over a field of characteristic zero. No new Spin carrier or normalizer predicate is
defined. The existing product-generated Mathlib spin group is compared with
the textbook even-unit, norm-one normalizer description by a theorem.

For the reverse implication, reflection factorization realizes the induced
isometry by a Lipschitz unit. The scalar kernel of twisted conjugation
then identifies the original even normalizing unit as a Lipschitz unit.
-/

open scoped Pointwise
open CliffordAlgebra QuadraticMap

namespace Langlands.ClassicalAndExceptionalGroups

section Field

variable {k : Type*} [Field k] [CharZero k] {M : Type*} [AddCommGroup M] [Module k M]
  [FiniteDimensional k M]

variable [Nontrivial M]

/-- An even Clifford unit normalizing the original vector subspace belongs
to the Lipschitz group of a nondegenerate finite-dimensional quadratic module over a field of characteristic zero.

Blueprint: classical_and_exceptional_groups.spin_normalizer_comparison
-/
theorem mem_lipschitzGroup_of_even_normalizes_over_field
    (Q : QuadraticForm k M) (hQ : Q.Nondegenerate)
    (u : (CliffordAlgebra Q)ˣ)
    (heven : (u : CliffordAlgebra Q) ∈ CliffordAlgebra.even Q)
    (hnormalizes : ConjAct.toConjAct u • LinearMap.range (CliffordAlgebra.ι Q) =
      LinearMap.range (CliffordAlgebra.ι Q)) :
    u ∈ lipschitzGroup Q := by
  let : Invertible (2 : k) := invertibleOfNonzero (by norm_num)
  let A := CliffordAlgebra Q
  let U : A := u
  let V : A := (u⁻¹ : Aˣ)
  have hUV : U * V = 1 := u.mul_inv
  have hVU : V * U = 1 := u.inv_mul
  let F : M →ₗ[k] M := (cliffordVectorProjectionOverField Q).comp
    ((LinearMap.mulRight k V).comp ((LinearMap.mulLeft k U).comp (ι Q)))
  have hF (v : M) : ι Q (F v) = U * ι Q v * V := by
    have h := Submodule.smul_mem_pointwise_smul (ι Q v) (ConjAct.toConjAct u)
      (LinearMap.range (ι Q)) (LinearMap.mem_range_self _ _)
    rw [hnormalizes, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct] at h
    change U * ι Q v * V ∈ LinearMap.range (ι Q) at h
    obtain ⟨w, hw⟩ := h
    change ι Q (cliffordVectorProjectionOverField Q (U * ι Q v * V)) = _
    rw [← hw, cliffordVectorProjectionOverField_ι]
  have hFi : Function.Injective F := by
    intro v w h
    apply clifford_ι_injective_over_field Q
    have he := congrArg (ι Q) h
    rw [hF, hF] at he
    have hc := congrArg (fun a : A ↦ V * a * U) he
    have hundo (a : A) : V * (U * a * V) * U = a := by
      calc
        _ = (V * U) * a * (V * U) := by simp only [mul_assoc]
        _ = a := by rw [hVU, one_mul, mul_one]
    simpa only [hundo] using hc
  let f := LinearEquiv.ofBijective F ⟨hFi, LinearMap.surjective_of_injective hFi⟩
  have hf (v : M) : Q (f v) = Q v := by
    apply (algebraMap k A).injective
    rw [← ι_sq_scalar, ← ι_sq_scalar]
    change ι Q (F v) * ι Q (F v) = ι Q v * ι Q v
    rw [hF]
    calc
      _ = U * (ι Q v * (V * U) * ι Q v) * V := by simp only [mul_assoc]
      _ = ι Q v * ι Q v := by
        rw [hVU, mul_one, ι_sq_scalar, (Algebra.commutes (Q v) U).symm,
          mul_assoc, hUV, mul_one]
  have hu (v : M) : ι Q (f v) * U = involute U * ι Q v := by
    change ι Q (F v) * U = _
    rw [hF, involute_eq_of_mem_even heven, mul_assoc, hVU, mul_one]
  obtain ⟨w, hw, hW⟩ := exists_lipschitzGroup_implements_isometry_over_field Q hQ f hf
  let W : A := w
  let W' : A := (w⁻¹ : Aˣ)
  let t := w⁻¹ * u
  have hWW' : W * W' = 1 := w.mul_inv
  have ht : (t : A) = W' * U := rfl
  have hα : involute W * involute W' = (1 : A) := by
    rw [← map_mul, hWW', map_one]
  have htwist (v : M) : ι Q v * (t : A) = involute (t : A) * ι Q v := by
    have hunit : IsUnit (involute W) := w.isUnit.map (involute (Q := Q)).toMonoidHom
    apply hunit.mul_left_cancel
    calc
      _ = (involute W * ι Q v) * W' * U := by rw [ht]; simp only [mul_assoc]
      _ = ι Q (f v) * U := by
        rw [← hW v, mul_assoc (ι Q (f v)) W W', hWW', mul_one]
      _ = involute U * ι Q v := hu v
      _ = involute W * (involute (t : A) * ι Q v) := by
        rw [ht, map_mul]
        simp only [← mul_assoc, hα, one_mul]
  obtain ⟨c, hc⟩ := exists_scalar_of_clifford_twisted_commutes_over_field Q hQ (t : A) htwist
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (QuadraticForm.associated_isSymm k Q)
  have hB := (nondegenerate_associated_iff (Q := Q)).mpr hQ
  let i : Fin (Module.finrank k M) := ⟨0, Module.finrank_pos⟩
  have hbi : Q (b i) ≠ 0 := by
    rw [← associated_eq_self_apply k Q]
    exact hb.not_isOrtho_basis_self_of_separatingLeft hB.1 i
  let : Invertible (Q (b i)) := invertibleOfNonzero hbi
  let : Invertible (ι Q (b i)) := invertibleιOfInvertible Q (b i)
  let a := unitOfInvertible (ι Q (b i))
  have ha : a ∈ lipschitzGroup Q := Subgroup.subset_closure ⟨b i, rfl⟩
  have hta : t * a ∈ lipschitzGroup Q := by
    apply Subgroup.subset_closure
    refine ⟨c • b i, ?_⟩
    change ι Q (c • b i) = (t : A) * ι Q (b i)
    rw [hc, map_smul, Algebra.smul_def]
  have htmem := (lipschitzGroup Q).mul_mem hta ((lipschitzGroup Q).inv_mem ha)
  rw [mul_assoc, mul_inv_cancel, mul_one] at htmem
  have humem := (lipschitzGroup Q).mul_mem hw htmem
  change w * (w⁻¹ * u) ∈ lipschitzGroup Q at humem
  simpa only [← mul_assoc, mul_inv_cancel, one_mul] using humem

/-- The existing spin group has the textbook description as the norm-one even
Clifford units that normalize the original vector subspace. Norm is expressed
using the existing Clifford reversion, and normalization is equality, not only
forward invariance.

Blueprint: classical_and_exceptional_groups.spin_normalizer_comparison
-/
theorem mem_spinGroup_iff_even_norm_one_normalizes_over_field
    (Q : QuadraticForm k M) (hQ : Q.Nondegenerate)
    (u : (CliffordAlgebra Q)ˣ) :
    (u : CliffordAlgebra Q) ∈ spinGroup Q ↔
      (u : CliffordAlgebra Q) ∈ CliffordAlgebra.even Q ∧
        CliffordAlgebra.reverse (u : CliffordAlgebra Q) * (u : CliffordAlgebra Q) = 1 ∧
        ConjAct.toConjAct u • LinearMap.range (CliffordAlgebra.ι Q) =
          LinearMap.range (CliffordAlgebra.ι Q) := by
  let : Invertible (2 : k) := invertibleOfNonzero (by norm_num)
  constructor
  · intro hu
    refine ⟨spinGroup.mem_even hu, ?_, spinGroup.conjAct_smul_range_ι hu⟩
    calc
      CliffordAlgebra.reverse (u : CliffordAlgebra Q) * (u : CliffordAlgebra Q) =
          star (u : CliffordAlgebra Q) * (u : CliffordAlgebra Q) := by
        rw [CliffordAlgebra.star_def, spinGroup.involute_eq hu]
      _ = 1 := spinGroup.star_mul_self_of_mem hu
  · rintro ⟨heven, hnorm, hnormalizes⟩
    have hstar : star (u : CliffordAlgebra Q) =
        CliffordAlgebra.reverse (u : CliffordAlgebra Q) := by
      rw [CliffordAlgebra.star_def, CliffordAlgebra.involute_eq_of_mem_even heven]
    have hleft : star (u : CliffordAlgebra Q) * (u : CliffordAlgebra Q) = 1 := by
      rw [hstar]
      exact hnorm
    have huinv : (u : CliffordAlgebra Q) *
        ((u⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = 1 := by
      simpa only [Units.val_mul, Units.val_one] using congrArg Units.val (mul_inv_cancel u)
    have hstarInv := congrArg
      (fun a : CliffordAlgebra Q ↦ a * ((u⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))
      hleft
    rw [mul_assoc, huinv, mul_one, one_mul] at hstarInv
    have hright : (u : CliffordAlgebra Q) * star (u : CliffordAlgebra Q) = 1 := by
      rw [hstarInv]
      exact huinv
    have hunitary : (u : CliffordAlgebra Q) ∈ unitary (CliffordAlgebra Q) :=
      ⟨hleft, hright⟩
    have hpin : (u : CliffordAlgebra Q) ∈ pinGroup Q :=
      pinGroup.units_mem_iff.mpr
        ⟨mem_lipschitzGroup_of_even_normalizes_over_field Q hQ u heven hnormalizes, hunitary⟩
    exact spinGroup.mem_iff.mpr ⟨hpin, heven⟩

end Field

variable {M : Type*} [AddCommGroup M] [Module ℝ M]
  [FiniteDimensional ℝ M]

variable [Nontrivial M]

/-- An even Clifford unit normalizing the original vector subspace belongs
to the Lipschitz group of a nondegenerate finite real quadratic module.

Blueprint: classical_and_exceptional_groups.spin_normalizer_comparison
-/
theorem mem_lipschitzGroup_of_even_normalizes
    (Q : QuadraticForm ℝ M) (hQ : Q.Nondegenerate)
    (u : (CliffordAlgebra Q)ˣ)
    (heven : (u : CliffordAlgebra Q) ∈ CliffordAlgebra.even Q)
    (hnormalizes : ConjAct.toConjAct u • LinearMap.range (CliffordAlgebra.ι Q) =
      LinearMap.range (CliffordAlgebra.ι Q)) :
    u ∈ lipschitzGroup Q := 
  mem_lipschitzGroup_of_even_normalizes_over_field Q hQ u heven hnormalizes

/-- The existing spin group has the textbook description as the norm-one even
Clifford units that normalize the original vector subspace. Norm is expressed
using the existing Clifford reversion, and normalization is equality, not only
forward invariance.

Blueprint: classical_and_exceptional_groups.spin_normalizer_comparison
-/
theorem mem_spinGroup_iff_even_norm_one_normalizes
    (Q : QuadraticForm ℝ M) (hQ : Q.Nondegenerate)
    (u : (CliffordAlgebra Q)ˣ) :
    (u : CliffordAlgebra Q) ∈ spinGroup Q ↔
      (u : CliffordAlgebra Q) ∈ CliffordAlgebra.even Q ∧
        CliffordAlgebra.reverse (u : CliffordAlgebra Q) * (u : CliffordAlgebra Q) = 1 ∧
        ConjAct.toConjAct u • LinearMap.range (CliffordAlgebra.ι Q) =
          LinearMap.range (CliffordAlgebra.ι Q) := 
  mem_spinGroup_iff_even_norm_one_normalizes_over_field Q hQ u

/-- A real Spin element acting trivially on the vector space is one of
the two scalar signs.

Blueprint: classical_and_exceptional_groups.spin_normalizer_comparison
-/
theorem coe_eq_one_or_neg_one_of_spinVectorAction_eq_one
    (Q : QuadraticForm ℝ M) (hQ : Q.Nondegenerate)
    (u : spinGroup Q) (hu : spinVectorAction Q u = 1) :
    (u : CliffordAlgebra Q) = 1 ∨ (u : CliffordAlgebra Q) = -1 := by
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  let A := CliffordAlgebra Q
  have hinv : ((u⁻¹ : spinGroup Q) : A) * (u : A) = 1 :=
    congrArg Subtype.val (inv_mul_cancel u)
  have hcomm (v : M) : ι Q v * (u : A) = involute (u : A) * ι Q v := by
    have h := ι_spinVectorAction Q u v
    rw [hu] at h
    change ι Q v = (u : A) * ι Q v * ((u⁻¹ : spinGroup Q) : A) at h
    have hp := congrArg (fun a : A ↦ a * (u : A)) h
    rw [mul_assoc ((u : A) * ι Q v), hinv, mul_one] at hp
    rw [spinGroup.involute_eq u.property]
    exact hp
  obtain ⟨c, hc⟩ := exists_scalar_of_clifford_twisted_commutes Q hQ (u : A) hcomm
  have hn := spinGroup.star_mul_self_of_mem u.property
  rw [CliffordAlgebra.star_def, spinGroup.involute_eq u.property, hc,
    reverse.commutes, ← map_mul] at hn
  have hc₂ : c ^ 2 = (1 : ℝ) ^ 2 := by
    rw [pow_two, one_pow]
    exact (algebraMap ℝ A).injective (hn.trans (map_one (algebraMap ℝ A)).symm)
  rcases eq_or_eq_neg_of_sq_eq_sq c 1 hc₂ with h | h
  · exact Or.inl (by rw [hc, h, map_one])
  · exact Or.inr (by rw [hc, h, map_neg, map_one])

end Langlands.ClassicalAndExceptionalGroups


