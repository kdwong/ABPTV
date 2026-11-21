import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteInducingClasses
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteSigns

/-! # The joint spin signs for the normalized matrix rotations -/

noncomputable section

open Matrix
open scoped BigOperators

namespace Langlands.RealCoveringGroups

variable {n : ℕ} {L F : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L] [ConnectedSpace L]
  [AddCommGroup F] [Module ℂ F]

local notation "J" => Fin (n + 1)
local notation "P" => Fin ((n + 1) / 2)
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ

variable (C : RealCoveringGroup.AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
  (hp : IsCoveringMap (C.proj : L → (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ)))
  (e : Fin ((n + 1) / 2) → (Fin 2 ⊕ Fin (Fintype.card (Fin (n + 1)) - 2)) ≃ Fin (n + 1))
  (he₀ : ∀ i, e i (.inl 0) = typeAConsecutivePlaneEmbedding n (i, false))
  (he₁ : ∀ i, e i (.inl 1) = typeAConsecutivePlaneEmbedding n (i, true))

local notation "γ" => typeACoveredCompactPlaneRotation C hp

private def complexUnitSign : ℤˣ →* ℂ :=
  (Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ)

private theorem complexUnitSign_injective : Function.Injective complexUnitSign :=
  Int.cast_injective.comp Units.val_injective

include he₀ he₁ in
private theorem typeA_exists_diagonal_reversal
    (s : P → ℤˣ) (hs : Even (n + 1) → ∏ i, s i = 1) :
    ∃ d : determinantOneDiagonalSigns J,
      ∀ i, d.val (e i (.inl 0)) = 1 ∧ d.val (e i (.inl 1)) = s i := by
  by_cases h : Even (n + 1)
  · obtain ⟨f, hf₀, hf₁⟩ := exists_typeAEvenPairingEquiv n (by
      obtain ⟨m, hm⟩ := h
      omega)
    obtain ⟨d, hd⟩ := exists_even_detOne_plane_reversals f s (hs h)
    refine ⟨d, fun i ↦ ?_⟩
    rw [he₀, he₁]
    change d.val (typeAConsecutivePairIndex i).castSucc = 1 ∧
      d.val (typeAConsecutivePairIndex i).succ = s i
    rw [← hf₀, ← hf₁]
    exact hd i
  · obtain ⟨f, hf₀, hf₁⟩ := exists_typeAOddPairingEquiv n (by
      obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp h
      omega)
    obtain ⟨d, hd⟩ := exists_odd_detOne_plane_reversals f s
    refine ⟨d, fun i ↦ ?_⟩
    rw [he₀, he₁]
    change d.val (typeAConsecutivePairIndex i).castSucc = 1 ∧
      d.val (typeAConsecutivePairIndex i).succ = s i
    rw [← hf₀, ← hf₁]
    exact hd i

include he₀ he₁ in
/-- The half rotations of the disjoint ordered planes commute in the
cover. This follows by lifting conjugation through the identity. -/
theorem typeA_covered_consecutive_halfRotations_commute (i j : P) :
    Commute (γ (e i) Real.pi) (γ (e j) Real.pi) := by
  by_cases hij : i = j
  · subst j
    exact Commute.refl _
  · have hc := conjugate_lifted_plane_rotation C hp (γ (e j)) (γ (e j)).continuous
      (typeACoveredCompactPlaneRotation_zero C hp (e j)) (γ (e i) Real.pi) true (fun t ↦ by
        simp only [if_true, typeACoveredCompactPlaneRotation_proj C hp]
        rw [(typeA_consecutivePlaneRotations_commute e he₀ he₁ hij Real.pi t).eq,
          mul_inv_cancel_right])
    exact mul_inv_eq_iff_eq_mul.mp (hc Real.pi)

include he₀ he₁ in
set_option backward.isDefEq.respectTransparency false in
/-- The level one-half factor contains the required simultaneous endpoint
signs. In even dimension the scalar on the product of the half rotations
fixes the product of the joint signs. -/
theorem exists_typeA_spin_signs_on_covered_planes [Nontrivial F]
    (hfull : ∀ f : U, γ f (2 * Real.pi) = C.z)
    (hn : 1 ≤ n) (μ₀ : Representation ℂ L F) (hg : C.IsGenuine μ₀)
    (b : TypeASpinLabel n)
    (hc : Even (n + 1) → ∀ v : F,
      μ₀ ((Finset.univ : Finset P).toList.map (fun i ↦ γ (e i) Real.pi)).prod v =
        ((-Complex.I) ^ ((n + 1) / 2) * (if b.val then -1 else 1)) • v)
    (k : ℕ) (hk : k ≤ (n + 1) / 2) :
    let negativeLast := if Even (n + 1) then Bool.xor (decide (Odd k)) b.val else false
    ∃ v : F, v ≠ 0 ∧ ∀ i : P, (Complex.I • μ₀ (γ (e i) Real.pi)) v =
      (if (i.val < k) ≠ (negativeLast = true ∧ i.val + 1 = (n + 1) / 2)
        then (-1 : ℂ) else 1) • v := by
  classical
  intro negativeLast
  let A (i : P) : Module.End ℂ F := Complex.I • μ₀ (γ (e i) Real.pi)
  have hg' (i : P) : μ₀ (γ (e i) (2 * Real.pi)) = -1 := by
    rw [hfull]
    exact LinearMap.ext (fun v ↦ hg v)
  have hA (i : P) : A i * A i = 1 := by
    dsimp only [A]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Complex.I_mul_I,
      ← map_mul, ← typeACoveredCompactPlaneRotation_add C hp (e i) Real.pi Real.pi, ← two_mul, hg',
      neg_one_smul, neg_neg]
  have hcomm (i j : P) : Commute (A i) (A j) := by
    show A i * A j = A j * A i
    simp only [A, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    rw [← map_mul, ← map_mul, (typeA_covered_consecutive_halfRotations_commute C hp e he₀ he₁ i j).eq]
  apply exists_typeA_spin_eigenvector_for_petite_weight (by omega) hk (decide (Even (n + 1)))
    negativeLast (if b.val then -1 else 1) A hA hcomm
  · intro s hs htotal
    let t (i : P) : ℤˣ := if s i = 1 then 1 else -1
    have ht (i : P) : complexUnitSign (t i) = s i := by
      rcases hs i with h | h <;> norm_num [t, h, complexUnitSign]
    have htp (hEven : Even (n + 1)) : ∏ i, t i = 1 := by
      apply complexUnitSign_injective
      rw [map_prod, map_one]
      simp_rw [ht]
      exact htotal (decide_eq_true hEven)
    obtain ⟨d, hd⟩ := typeA_exists_diagonal_reversal e he₀ he₁ t htp
    obtain ⟨g, hg⟩ := C.surjective (diagonalSignsToSpecialOrthogonal d)
    refine ⟨LinearMap.GeneralLinearGroup.toLinearEquiv (μ₀.asGroupHom g), fun i v ↦ ?_⟩
    let ε := decide (s i = 1)
    have hε : (d.val (e i (.inl 0)) = d.val (e i (.inl 1))) ↔ s i = 1 := by
      rw [(hd i).1, (hd i).2]
      constructor
      · intro H
        rw [← ht, ← H, map_one]
      · intro H
        apply complexUnitSign_injective
        rw [map_one, ht, H]
    have hproj (x : ℝ) : C.proj g * C.proj (γ (e i) x) * (C.proj g)⁻¹ =
        C.proj (γ (e i) (if ε then x else -x)) := by
      simp only [hg, typeACoveredCompactPlaneRotation_proj C hp]
      apply mul_inv_eq_iff_eq_mul.mpr
      simpa only [hε, ε, decide_eq_true_eq] using typeA_planeRotation_mul_signs (e i) d x
    have H := typeA_endpoint_sign_conjugation μ₀ (γ (e i))
      (typeACoveredCompactPlaneRotation_zero C hp (e i))
      (typeACoveredCompactPlaneRotation_add C hp (e i)) (hg' i) g ε
      (conjugate_lifted_plane_rotation C hp (γ (e i)) (γ (e i)).continuous
        (typeACoveredCompactPlaneRotation_zero C hp (e i)) g ε hproj) v
    have hone : (-1 : ℂ) ≠ 1 := by norm_num
    rcases hs i with h | h <;> simpa [ε, h, A, hone] using H
  · intro h
    have hEven := of_decide_eq_true h
    simp only [negativeLast, if_pos hEven]
    rcases Nat.even_or_odd k with hK | hK
    · have hNot : ¬ Odd k := Nat.not_odd_iff_even.mpr hK
      rw [hK.neg_one_pow]
      cases b.val <;> simp [hNot]
    · rw [hK.neg_one_pow]
      cases b.val <;> simp [hK]
  · intro ht η v hv hη
    have h := typeA_half_rotation_product_apply_of_joint_sign μ₀
      (fun i ↦ γ (e i) Real.pi) η v hη (Finset.univ : Finset P).toList
    rw [hc (of_decide_eq_true ht), Finset.length_toList, Finset.card_univ, Fintype.card_fin,
      Finset.prod_map_toList] at h
    exact (mul_right_inj' (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero))).mp
      ((smul_left_injective ℂ hv h).symm)

end Langlands.RealCoveringGroups
