import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicCoordinates

/-! # Coordinate-plane reflection in the isotropic basis -/

noncomputable section

open Matrix

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

set_option maxHeartbeats 750000 in
/-- The coordinate reflection of the second real axis of a plane
becomes a monomial matrix in the paired isotropic basis.

Blueprint: unitary_shimura.type_a_isotropic_plane_reflection
-/
theorem typeAOrthogonalIsotropicChange_reflection {κ : Type*} [Fintype κ] [DecidableEq κ] (a : κ) :
    let s : κ ⊕ κ ≃ κ ⊕ κ := Equiv.swap (.inl a) (.inr a)
    let c : κ ⊕ κ → ℂ := Sum.elim (fun i ↦ if i = a then 2 else 1)
      (fun i ↦ if i = a then (2 : ℂ)⁻¹ else 1)
    let R := Matrix.diagonal (fun j : κ ⊕ κ ↦ if j = .inr a then (-1 : ℂ) else 1)
    R * orthogonalIsotropicChange = orthogonalIsotropicChange * orthogonalPairingMonomialMatrix s c := by
  intro s c R
  ext (i | i) (j | j) <;>
    rw [Matrix.diagonal_mul, mul_orthogonalPairingMonomialMatrix_apply] <;>
    by_cases hij : i = j <;> by_cases hia : i = a <;> by_cases hja : j = a <;>
    simp_all [orthogonalIsotropicChange, c, s, Equiv.swap_apply_def,
      Sum.inl_ne_inr, Sum.inr_ne_inl, div_eq_mul_inv]

section RootVector

attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [DecidableEq J]

private theorem monomial_sandwich_apply (σ : J → J) (hσ : Function.Involutive σ)
    (c : J → ℂ) (X : Matrix J J ℂ) (i j : J) :
    (orthogonalPairingMonomialMatrix σ c * X * orthogonalPairingMonomialMatrix σ c) i j =
      c (σ i) * X (σ i) (σ j) * c j := by
  rw [mul_orthogonalPairingMonomialMatrix_apply]
  have he (k : J) : i = σ k ↔ k = σ i := by
    constructor
    · rintro rfl
      exact (hσ k).symm
    · rintro rfl
      exact (hσ i).symm
  simp [Matrix.mul_apply, orthogonalPairingMonomialMatrix, he, ite_mul]

private theorem monomial_sandwich_single (σ : J → J) (hσ : Function.Involutive σ)
    (c : J → ℂ) (a b : J) :
    orthogonalPairingMonomialMatrix σ c * Matrix.single a b 1 *
      orthogonalPairingMonomialMatrix σ c =
        (c a * c (σ b)) • Matrix.single (σ a) (σ b) 1 := by
  ext i j
  rw [monomial_sandwich_apply σ hσ, Matrix.smul_apply, smul_eq_mul]
  have hs (a i : J) : a = σ i ↔ σ a = i := by
    constructor
    · intro h
      exact (congrArg σ h).trans (hσ i)
    · intro h
      rw [← h, hσ]
  simp only [Matrix.single_apply, hs a i, hs b j]
  split_ifs with h
  · rcases h with ⟨hi, hj⟩
    subst i
    subst j
    simp only [hσ a, mul_one]
  · simp

/-- A monomial involution of the coordinate labels that respects the
pairing carries a paired root vector to a scalar multiple of the
root vector at the permuted labels.

Blueprint: unitary_shimura.type_a_isotropic_plane_reflection
-/
theorem orthogonalPairingMonomialMatrix_sandwich_rootVector (opp : J → J)
    (ho : Function.Involutive opp)
    (σ : J → J) (hσ : Function.Involutive σ) (hσo : ∀ i, σ (opp i) = opp (σ i))
    (c : J → ℂ) (hc : ∀ i, c (opp i) = c (σ i)) (a b : J) :
    let D := orthogonalPairingMonomialMatrix σ c
    D * (orthogonalPairingRootVector opp ho a b : Matrix J J ℂ) * D =
      (c a * c (σ b)) • (orthogonalPairingRootVector opp ho (σ a) (σ b) : Matrix J J ℂ) := by
  intro D
  change D * (Matrix.single a b 1 - Matrix.single (opp b) (opp a) 1) * D =
    (c a * c (σ b)) • (Matrix.single (σ a) (σ b) 1 -
      Matrix.single (opp (σ b)) (opp (σ a)) 1)
  rw [mul_sub, sub_mul, smul_sub, monomial_sandwich_single σ hσ,
    monomial_sandwich_single σ hσ, hσo, hσo, hc, hc, hσ, mul_comm (c (σ b))]

end RootVector

private theorem swap_preserves_height_lt {J : Type*} [DecidableEq J]
    (h : J → ℝ) {a b x y : J} (hab : h a < h b)
    (hout : ∀ i, i ≠ a → i ≠ b → h i < h a ∨ h b < h i)
    (hxy : h y < h x) (hpair : ¬ (x = b ∧ y = a)) :
    h (Equiv.swap a b y) < h (Equiv.swap a b x) := by
  by_cases hxa : x = a
  · subst x
    have hya : y ≠ a := fun hy ↦ (lt_irrefl _ : ¬ h a < h a) (hy ▸ hxy)
    have hyb : y ≠ b := fun hy ↦ (not_lt_of_ge hab.le) (hy ▸ hxy)
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hya hyb]
    exact hxy.trans hab
  by_cases hxb : x = b
  · subst x
    have hya : y ≠ a := fun hy ↦ hpair ⟨rfl, hy⟩
    have hyb : y ≠ b := fun hy ↦ (lt_irrefl _ : ¬ h b < h b) (hy ▸ hxy)
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hya hyb]
    exact (hout y hya hyb).resolve_right (not_lt_of_ge hxy.le)
  rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  by_cases hya : y = a
  · subst y
    rw [Equiv.swap_apply_left]
    exact (hout x hxa hxb).resolve_left (not_lt_of_ge hxy.le)
  by_cases hyb : y = b
  · subst y
    rw [Equiv.swap_apply_right]
    exact hab.trans hxy
  rw [Equiv.swap_apply_of_ne_of_ne hya hyb]
  exact hxy

attribute [local instance] LieRing.ofAssociativeRing in
/-- The final-plane reflection preserves the sign of each positive height
difference for a nonzero paired root matrix.

Blueprint: unitary_shimura.type_a_last_plane_reflection_positive_roots
-/
theorem typeALastPlaneSwap_positive_or_zero (r : ℕ) :
    let J := Fin (r + 1) ⊕ Fin (r + 1)
    let h : J → ℝ := Sum.elim (fun i ↦ -((r + 1 : ℕ) - (i.val : ℝ)))
      (fun i ↦ (r + 1 : ℕ) - (i.val : ℝ))
    let σ : J ≃ J := Equiv.swap (.inl (Fin.last r)) (.inr (Fin.last r))
    ∀ x y, h y < h x → h (σ y) < h (σ x) ∨
      (orthogonalPairingRootVector orthogonalEvenOpposite orthogonalEvenOpposite_involutive
        x y : Matrix J J ℂ) = 0 := by
  intro J h σ x y hxy
  let a : J := .inl (Fin.last r)
  let b : J := .inr (Fin.last r)
  have ha : h a = -1 := by
    change -(((r + 1 : ℕ) : ℝ) - (r : ℝ)) = -1
    push_cast
    ring
  have hb : h b = 1 := by
    change ((r + 1 : ℕ) : ℝ) - (r : ℝ) = 1
    push_cast
    ring
  have hab : h a < h b := by rw [ha, hb]; norm_num
  have hlt (i : Fin (r + 1)) (hi : i ≠ Fin.last r) : (i.val : ℝ) < (r : ℝ) := by
    have hne : i.val ≠ r := fun he ↦ hi (Fin.ext he)
    have hit := i.isLt
    exact_mod_cast (show i.val < r by omega)
  have hout (i : J) (hia : i ≠ a) (hib : i ≠ b) : h i < h a ∨ h b < h i := by
    rcases i with i | i
    · left
      have hi := hlt i (fun he ↦ hia (congrArg Sum.inl he))
      rw [ha]
      change -(((r + 1 : ℕ) : ℝ) - (i.val : ℝ)) < -1
      push_cast
      linarith
    · right
      have hi := hlt i (fun he ↦ hib (congrArg Sum.inr he))
      rw [hb]
      change 1 < ((r + 1 : ℕ) : ℝ) - (i.val : ℝ)
      push_cast
      linarith
  by_cases hp : x = b ∧ y = a
  · rcases hp with ⟨rfl, rfl⟩
    right
    change Matrix.single b a (1 : ℂ) - Matrix.single b a 1 = 0
    exact sub_self _
  · exact Or.inl (swap_preserves_height_lt h hab hout hxy hp)

end Langlands.RealCoveringGroups
