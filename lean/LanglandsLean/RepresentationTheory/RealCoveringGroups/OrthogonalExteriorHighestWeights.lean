import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicSl2

/-! # Highest weights of paired orthogonal exterior tensors

The home node is `unitary_shimura.orthogonal_exterior_weights`.
-/

noncomputable section

open Module Set
open scoped BigOperators

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {J ι U : Type*} [Fintype J] [DecidableEq J] [Fintype ι]
  [AddCommGroup U] [Module ℂ U]
  {opp : J → J} (hopp : Function.Involutive opp)

local notation "L" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)
local notation "R" => orthogonalPairingRootVector opp hopp

private def coordinateSign (p q : ι → J) (i : ι) (x : J) : ℤ :=
  (if x = p i then 1 else 0) - (if x = q i then 1 else 0)

omit [AddCommGroup U] [Module ℂ U] in
/-- The diagonal skew-adjoint matrices are spanned by the diagonal
paired matrix units attached to one coordinate from each isotropic pair.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem orthogonalPairingDiagonal_eq_sum_coordinates
    (p : ι ↪ J) (hq : ∀ i j, p i ≠ opp (p j))
    (hcover : ∀ x, (∃ i, p i = x) ∨ (∃ i, opp (p i) = x) ∨ opp x = x)
    (a : J → ℂ) (ha : ∀ i, a (opp i) = -a i) :
    orthogonalPairingDiagonal opp hopp a ha = ∑ i, a (p i) • R (p i) (p i) := by
  classical
  apply Subtype.ext
  change Matrix.diagonal a = ((∑ i, a (p i) • R (p i) (p i) : L) : Matrix J J ℂ)
  let C : L →ₗ[ℂ] Matrix J J ℂ := (L).toSubmodule.subtype
  change Matrix.diagonal a = C (∑ i, a (p i) • R (p i) (p i))
  simp only [map_sum, map_smul]
  have hval (i : ι) : C (R (p i) (p i)) =
      Matrix.diagonal (fun x ↦ (if x = p i then (1 : ℂ) else 0) -
        (if x = opp (p i) then 1 else 0)) := orthogonalPairingRootVector_eq_diagonal opp hopp _
  simp_rw [hval]
  ext x y
  by_cases hxy : x = y
  · subst y
    simp only [Matrix.diagonal_apply_eq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rcases hcover x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | h
    · simp only [if_neg (hq i _), sub_zero, p.injective.eq_iff, mul_ite, mul_zero, mul_one]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]
    · simp only [if_neg (Ne.symm (hq _ i)), zero_sub, hopp.injective.eq_iff, neg_ite, neg_zero,
        mul_ite, mul_zero, mul_neg, mul_one, p.injective.eq_iff, ha]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]
    · have hp (i : ι) : x ≠ p i := fun he ↦ hq i i (by rw [← he, h])
      have hq' (i : ι) : x ≠ opp (p i) := fun he ↦ hp i (by rw [← h, he, hopp])
      have hz : a x = 0 := by
        have he := ha x
        rw [h] at he
        linear_combination (1/2 : ℂ) * he
      simp only [if_neg (hp _), if_neg (hq' _), sub_zero, mul_zero, Finset.sum_const_zero, hz]
  · simp only [Matrix.diagonal_apply_ne _ hxy, Matrix.sum_apply, Matrix.smul_apply,
      smul_zero, Finset.sum_const_zero]

omit [Fintype J] [Fintype ι] in
private theorem rootShift_has_dominant_coordinate
    (p : ι ↪ J) (h : J → ℝ)
    (hh : ∀ x, h (opp x) = -h x) (hinj : Function.Injective h)
    (hpos : ∀ i, 0 < h (p i)) (hsurj : ∀ x, 0 < h x → ∃ i, p i = x)
    (m : ι → ℤ) (hdom : ∀ i j, h (p j) < h (p i) → |m j| ≤ m i)
    (hodd : ∀ x, opp x = x → ∀ i, 0 ≤ m i)
    (x y : J) (hxy : h y < h x) (hxy' : -h y < h x) :
    let d (i : ι) := coordinateSign p (opp ∘ p) i x - coordinateSign p (opp ∘ p) i y
    ∃ i, d i = 1 ∧ ∀ j, d j ≠ 0 → |m j| ≤ m i := by
  intro d
  have hx : 0 < h x := by linarith
  obtain ⟨i, hi⟩ := hsurj x hx
  have hiq (j : ι) : h (opp (p j)) < 0 := by rw [hh]; exact neg_neg_of_pos (hpos j)
  have hxq (j : ι) : x ≠ opp (p j) := fun he ↦ (lt_asymm hx (he ▸ hiq j))
  have hyp : y ≠ p i := fun he ↦ hxy.ne (congrArg h (he.trans hi))
  have hyq : y ≠ opp (p i) := by
    intro he
    rw [he, hh, hi, neg_neg] at hxy'
    exact (lt_irrefl _ hxy')
  have hdi : d i = 1 := by
    simp only [d, coordinateSign, Function.comp_apply, if_pos hi.symm, if_neg (hxq i),
      if_neg hyp, if_neg hyq, sub_zero, sub_self]
  have hmi : 0 ≤ m i := by
    rcases lt_trichotomy 0 (h y) with hy | hy | hy
    · obtain ⟨j, hj⟩ := hsurj y hy
      exact (abs_nonneg (m j)).trans (hdom i j (by rwa [hi, hj]))
    · have hyfix : opp y = y := hinj (by rw [hh, ← hy, neg_zero])
      exact hodd y hyfix i
    · obtain ⟨j, hj⟩ := hsurj (opp y) (by rw [hh]; exact neg_pos.mpr hy)
      exact (abs_nonneg (m j)).trans (hdom i j (by rwa [hi, hj, hh]))
  refine ⟨i, hdi, fun j hj ↦ ?_⟩
  by_cases hij : j = i
  · subst j
    rw [abs_of_nonneg hmi]
  · have hxp : x ≠ p j := fun he ↦ hij (p.injective (he.symm.trans hi.symm))
    apply hdom
    rw [hi]
    by_cases hyp' : y = p j
    · rwa [← hyp']
    · by_cases hyq' : y = opp (p j)
      · rw [hyq', hh, neg_neg] at hxy'
        exact hxy'
      · exact (hj (by simp [d, coordinateSign, hxp, hxq j, hyp', hyq'])).elim

omit [Fintype ι] [AddCommGroup U] [Module ℂ U] in
private theorem bracket_rootVector_coordinate
    (p : ι ↪ J) (i : ι) (x y : J) :
    ⁅R (p i) (p i), R x y⁆ =
      ((coordinateSign p (opp ∘ p) i x - coordinateSign p (opp ∘ p) i y : ℤ) : ℂ) •
        R x y := by
  let a (z : J) := (coordinateSign p (opp ∘ p) i z : ℂ)
  have ha (z : J) : a (opp z) = -a z := by
    have h₁ : opp z = p i ↔ z = opp (p i) :=
      ⟨fun he ↦ by rw [← he, hopp], fun he ↦ by rw [he, hopp]⟩
    have h₂ : opp z = opp (p i) ↔ z = p i := hopp.injective.eq_iff
    simp only [a, coordinateSign, Function.comp_apply, Int.cast_sub, h₁, h₂]
    ring
  have hD : R (p i) (p i) = orthogonalPairingDiagonal opp hopp a ha := by
    apply Subtype.ext
    rw [orthogonalPairingRootVector_eq_diagonal]
    change _ = Matrix.diagonal a
    congr 1
    funext z
    simp only [a, coordinateSign, Function.comp_apply, Int.cast_sub]
    split_ifs <;> simp
  rw [hD, lie_orthogonalPairingDiagonal_rootVector, Int.cast_sub]

omit [Fintype ι] in
private theorem exists_basis_weight_of_jointEigenvector
    {B : Type*} (b : Basis B ℂ U) (D : ι → Module.End ℂ U) (wt : B → ι → ℤ)
    (hD : ∀ i s, D i (b s) = (wt s i : ℂ) • b s)
    (w : U) (hw : w ≠ 0) (m : ι → ℤ)
    (hm : ∀ i, D i w = (m i : ℂ) • w) :
    ∃ s, ∀ i, wt s i = m i := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, b.repr w s ≠ 0 := by
    by_contra! hz
    apply hw
    apply b.repr.injective
    ext s
    simpa only [map_zero, Finsupp.zero_apply] using hz s
  refine ⟨s, fun i ↦ ?_⟩
  have heq : (b.coord s).comp (D i) = (wt s i : ℂ) • b.coord s := by
    apply b.ext
    intro t
    rw [LinearMap.comp_apply, hD, map_smul, LinearMap.smul_apply]
    by_cases he : t = s
    · subst t
      rfl
    · have hz : b.coord s (b t) = 0 := by simp [Basis.coord_apply, he]
      rw [hz, smul_zero, smul_zero]
  have he := congrArg (b.coord s) (hm i)
  change ((b.coord s).comp (D i)) w = _ at he
  rw [heq, LinearMap.smul_apply, map_smul] at he
  exact Int.cast_injective (mul_right_cancel₀ hs he)

/-- A dominant orthogonal weight with coordinates of absolute value at most
two is a highest weight in the two exterior degrees determined by its
nonzero coordinates and its coordinates of absolute value two.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
theorem exists_orthogonalExterior_highestWeight_line
    (p : ι ↪ J) (h : J → ℝ)
    (hh : ∀ x, h (opp x) = -h x) (hinj : Function.Injective h)
    (hpos : ∀ i, 0 < h (p i)) (hsurj : ∀ x, 0 < h x → ∃ i, p i = x)
    (m : ι → ℤ) (hm : ∀ i, |m i| ≤ 2)
    (hdom : ∀ i j, h (p j) < h (p i) → |m j| ≤ m i)
    (hodd : ∀ x, opp x = x → ∀ i, 0 ≤ m i)
    (r s : ℕ) (hr : r = (Finset.univ.filter fun i ↦ m i ≠ 0).card)
    (hs : s = (Finset.univ.filter fun i ↦ |m i| = 2).card)
    (b : Basis (powersetCard J r × powersetCard J s) ℂ U)
    (F : L →ₗ⁅ℂ⁆ Module.End ℂ U)
    (hF : ∀ i ST, F (R (p i) (p i)) (b ST) =
      (orthogonalExteriorPairWeight p (opp ∘ p) ST.1.val ST.2.val i : ℂ) • b ST) :
    ∃ ST : powersetCard J r × powersetCard J s,
      b ST ≠ 0 ∧ (∀ i, F (R (p i) (p i)) (b ST) = (m i : ℂ) • b ST) ∧
      (∀ u, (∀ i, F (R (p i) (p i)) u = (m i : ℂ) • u) → u ∈ ℂ ∙ b ST) ∧
      ∀ x y, h y < h x → F (R x y) (b ST) = 0 := by
  let q : ι → J := opp ∘ p
  have hq : Function.Injective q := hopp.injective.comp p.injective
  have hpq (i j : ι) : p i ≠ q j := by
    intro he
    have he' := congrArg h he
    change h (p i) = h (opp (p j)) at he'
    rw [hh] at he'
    linarith [hpos i, hpos j]
  let D (i : ι) := F (R (p i) (p i))
  obtain ⟨ST, hST, hweight, hline⟩ :=
    exists_orthogonalExteriorPairWeight_line p q p.injective hq hpq m hm r s hr hs b D hF
  refine ⟨ST, hST, hweight, hline, ?_⟩
  have hraise (x y : J) (hxy : h y < h x) (hxy' : -h y < h x) : F (R x y) (b ST) = 0 := by
    let d (i : ι) := coordinateSign p q i x - coordinateSign p q i y
    obtain ⟨i, hi, hdi⟩ := rootShift_has_dominant_coordinate p h hh hinj hpos hsurj
      m hdom hodd x y hxy hxy'
    let u := F (R x y) (b ST)
    have hu (j : ι) : D j u = ((m j + d j : ℤ) : ℂ) • u := by
      have hb := congrArg (fun A : L ↦ F A (b ST))
        (bracket_rootVector_coordinate hopp p j x y)
      simp only [F.map_lie, map_smul, LinearMap.smul_apply] at hb
      change D j u - F (R x y) (D j (b ST)) = (d j : ℂ) • u at hb
      rw [hweight, map_smul] at hb
      rw [Int.cast_add, add_smul, add_comm]
      exact (sub_eq_iff_eq_add.mp hb)
    by_contra hn
    obtain ⟨UV, hUV⟩ := exists_basis_weight_of_jointEigenvector b D
      (fun UV ↦ orthogonalExteriorPairWeight p q UV.1.val UV.2.val) hF u hn
      (fun j ↦ m j + d j) hu
    exact orthogonalExteriorPairWeight_ne_of_positive_shift p q p.injective hq hpq m d hm i hi hdi
      UV.1.val UV.2.val ((powersetCard.card_eq UV.1).trans hr)
      ((powersetCard.card_eq UV.2).trans hs) hUV
  intro x y hxy
  rcases lt_trichotomy (-h y) (h x) with he | he | he
  · exact hraise x y hxy he
  · have ho : x = opp y := hinj (by rw [hh, he])
    have hz := orthogonalPairingRootVector_opp_eq_neg opp hopp x y
    have ho' : opp x = y := (congrArg opp ho).trans (hopp y)
    conv at hz => lhs; rw [← ho, ho']
    have hz' : R x y = 0 := by
      have hsum : R x y + R x y = 0 := neg_eq_iff_add_eq_zero.mp hz.symm
      have heq : (2 : ℂ) • R x y = 0 := by simpa only [two_smul] using hsum
      exact (smul_eq_zero.mp heq).resolve_left (by norm_num)
    rw [hz', map_zero, LinearMap.zero_apply]
  · have h₁ : h (opp x) < h (opp y) := by rw [hh, hh]; linarith
    have h₂ : -h (opp x) < h (opp y) := by rw [hh, hh, neg_neg]; exact he
    have hzero := hraise (opp y) (opp x) h₁ h₂
    rwa [orthogonalPairingRootVector_opp_eq_neg, map_neg, LinearMap.neg_apply, neg_eq_zero] at hzero

end Langlands.RealCoveringGroups
