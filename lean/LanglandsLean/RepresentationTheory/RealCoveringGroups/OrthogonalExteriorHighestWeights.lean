import LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearRankOneIntegration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicSl2
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteRestrictionIntertwining
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GenuinePeriodicHalfIntegralWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteNormalizerRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteSignedWeights
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.DifferentiatedFiniteRepresentation
import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.TensorProductUnitarity
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Exterior and genuine orthogonal highest weights

Home node: unitary_shimura.orthogonal_exterior_weights.
-/

noncomputable section

open Module Set LieAlgebra
open scoped BigOperators ContDiff Manifold LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false

attribute [local instance] complexModuleReal complexModuleScalarTower
attribute [local instance] LieRing.ofAssociativeRing

section ExteriorHighestWeights

variable {J ι U : Type*} [Fintype J] [DecidableEq J] [Fintype ι]
  [AddCommGroup U] [Module ℂ U]
  {opp : J → J} (hopp : Function.Involutive opp)

local notation "L" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)
local notation "R" => orthogonalPairingRootVector opp hopp

/-- The difference of the two indicated coordinate functions. -/
-- Deliberately unmarked: this is the coordinate sign for the specified pair.
def orthogonalCoordinateSign (p q : ι → J) (i : ι) (x : J) : ℤ :=
  (if x = p i then 1 else 0) - (if x = q i then 1 else 0)

/-- Annihilation for one member of each opposite paired-root identity
implies annihilation for every positive paired root. -/
theorem orthogonalPairing_positiveRoot_annihilation
    (h : J → ℝ) (hh : ∀ u, h (opp u) = -h u) (hinj : Function.Injective h)
    (D : L →ₗ⁅ℂ⁆ Module.End ℂ U) (x : U)
    (hkill : ∀ u v, h v < h u → -h v < h u → D (R u v) x = 0) :
    ∀ u v, h v < h u → D (R u v) x = 0 := by
  intro u v huv
  by_cases hzero : u = opp v
  · subst u; simp
  by_cases hsum : -h v < h u
  · exact hkill u v huv hsum
  have hne : h u ≠ -h v := fun he ↦ hzero (hinj (he.trans (hh v).symm))
  have hlt : h u < -h v := (lt_or_eq_of_le (le_of_not_gt hsum)).resolve_right hne
  have he := hkill (opp v) (opp u) (by rw [hh, hh]; linarith)
    (by rw [hh, hh, neg_neg]; exact hlt)
  simpa only [orthogonalPairingRootVector_opp_eq_neg, map_neg, LinearMap.neg_apply,
    neg_eq_zero] using he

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
/-- A positive orthogonal root shift changes a coordinate dominating
all other changed highest-weight coordinates. -/
theorem orthogonalRootShift_dominant_coordinate
    (p : ι ↪ J) (h : J → ℝ)
    (hh : ∀ x, h (opp x) = -h x) (hinj : Function.Injective h)
    (hpos : ∀ i, 0 < h (p i)) (hsurj : ∀ x, 0 < h x → ∃ i, p i = x)
    (m : ι → ℤ) (hdom : ∀ i j, h (p j) < h (p i) → |m j| ≤ m i)
    (hodd : ∀ x, opp x = x → ∀ i, 0 ≤ m i)
    (x y : J) (hxy : h y < h x) (hxy' : -h y < h x) :
    let d (i : ι) := orthogonalCoordinateSign p (opp ∘ p) i x - orthogonalCoordinateSign p (opp ∘ p) i y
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
    simp only [d, orthogonalCoordinateSign, Function.comp_apply, if_pos hi.symm, if_neg (hxq i),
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
      · exact (hj (by simp [d, orthogonalCoordinateSign, hxp, hxq j, hyp', hyq'])).elim

omit [Fintype ι] [AddCommGroup U] [Module ℂ U] in
/-- A paired diagonal matrix unit acts on a root vector by its
coordinate difference. -/
theorem orthogonalPairingRootVector_diagonal_bracket
    (p : ι ↪ J) (i : ι) (x y : J) :
    ⁅R (p i) (p i), R x y⁆ =
      ((orthogonalCoordinateSign p (opp ∘ p) i x - orthogonalCoordinateSign p (opp ∘ p) i y : ℤ) : ℂ) •
        R x y := by
  let a (z : J) := (orthogonalCoordinateSign p (opp ∘ p) i z : ℂ)
  have ha (z : J) : a (opp z) = -a z := by
    have h₁ : opp z = p i ↔ z = opp (p i) :=
      ⟨fun he ↦ by rw [← he, hopp], fun he ↦ by rw [he, hopp]⟩
    have h₂ : opp z = opp (p i) ↔ z = p i := hopp.injective.eq_iff
    simp only [a, orthogonalCoordinateSign, Function.comp_apply, Int.cast_sub, h₁, h₂]
    ring
  have hD : R (p i) (p i) = orthogonalPairingDiagonal opp hopp a ha := by
    apply Subtype.ext
    rw [orthogonalPairingRootVector_eq_diagonal]
    change _ = Matrix.diagonal a
    congr 1
    funext z
    simp only [a, orthogonalCoordinateSign, Function.comp_apply, Int.cast_sub]
    split_ifs <;> simp
  rw [hD, lie_orthogonalPairingDiagonal_rootVector, Int.cast_sub]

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
    let d (i : ι) := orthogonalCoordinateSign p q i x - orthogonalCoordinateSign p q i y
    obtain ⟨i, hi, hdi⟩ := orthogonalRootShift_dominant_coordinate p h hh hinj hpos hsurj
      m hdom hodd x y hxy hxy'
    let u := F (R x y) (b ST)
    have hu (j : ι) : D j u = ((m j + d j : ℤ) : ℂ) • u := by
      have hb := congrArg (fun A : L ↦ F A (b ST))
        (orthogonalPairingRootVector_diagonal_bracket hopp p j x y)
      simp only [F.map_lie, map_smul, LinearMap.smul_apply] at hb
      change D j u - F (R x y) (D j (b ST)) = (d j : ℂ) • u at hb
      rw [hweight, map_smul] at hb
      rw [Int.cast_add, add_smul, add_comm]
      exact (sub_eq_iff_eq_add.mp hb)
    by_contra hn
    obtain ⟨UV, hUV⟩ := Finsupp.ne_iff.mp (b.repr.map_ne_zero_iff.mpr hn)
    have hweight (j : ι) : orthogonalExteriorPairWeight p q UV.1.val UV.2.val j = m j + d j :=
      Int.cast_injective (eigenvalue_eq_of_basis_coefficient b (D j)
        (fun ST ↦ (orthogonalExteriorPairWeight p q ST.1.val ST.2.val j : ℂ)) (hF j)
        u _ (hu j) UV hUV)
    exact orthogonalExteriorPairWeight_ne_of_positive_shift p q p.injective hq hpq m d hm i hi hdi
      UV.1.val UV.2.val ((powersetCard.card_eq UV.1).trans hr)
      ((powersetCard.card_eq UV.2).trans hs) hweight
  exact orthogonalPairing_positiveRoot_annihilation hopp h hh hinj F (b ST) hraise

end ExteriorHighestWeights

section GenuineTensorHighestWeights

section TensorWeights
open Set

variable {ι F V : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup F] [Module ℂ F] [AddCommGroup V] [Module ℂ V]
  {r k : ℕ} (p : Fin r × Bool ↪ ι)

/-- The transposition of the two entries of a prescribed coordinate plane. -/
def typeAPlaneSwap (j : Fin r) : Equiv.Perm ι := Equiv.swap (p (j, false)) (p (j, true))

private def subsetTensorCoordinates (k : ℕ) :
    F ⊗[ℂ] (powersetCard ι k → ℂ) ≃ₗ[ℂ] (powersetCard ι k → F) :=
  TensorProduct.piScalarRight ℂ ℂ F (powersetCard ι k)

private theorem subsetTensorCoordinates_shift (k : ℕ) (A : Module.End ℂ F) (j : Fin r)
    (x : F ⊗[ℂ] (powersetCard ι k → ℂ)) :
    subsetTensorCoordinates k (TensorProduct.map A
        ((2 : ℂ) • unsignedSubsetRepresentation k (typeAPlaneSwap p j) - 1) x) =
      fun S ↦ A ((2 : ℂ) • subsetTensorCoordinates k x
        (powersetCard.map k (typeAPlaneSwap p j).toEmbedding S) - subsetTensorCoordinates k x S) := by
  induction x using TensorProduct.induction_on with
  | zero => ext S; simp
  | tmul v f =>
    ext S
    simp [subsetTensorCoordinates, unsignedSubsetRepresentation, typeAPlaneSwap,
      TensorProduct.tmul_sub, sub_smul, mul_smul]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]; funext S; simp only [Pi.add_apply, map_sub, map_add, smul_add]
    abel

/-- In the subset realization, an occurring doubled weight has at most
$k$ coordinates of absolute value three. One nonzero subset coefficient
must meet a different column for each such coordinate. -/
theorem card_large_weight_le_of_subset_tensor
    (D : Fin r → Module.End ℂ V) (A : Fin r → Module.End ℂ F)
    (hA : ∀ j, A j * A j = 1)
    (e : V →ₗ[ℂ] F ⊗[ℂ] (powersetCard ι k → ℂ)) (he : Function.Injective e)
    (hD : ∀ j v, e (D j v) = TensorProduct.map (A j)
      ((2 : ℂ) • unsignedSubsetRepresentation k (typeAPlaneSwap p j) - 1) (e v))
    (m : Fin r → ℤ) (v : V) (hv : v ≠ 0) (hm : ∀ j, D j v = (m j : ℂ) • v) :
    (Finset.univ.filter fun j ↦ |m j| = 3).card ≤ k := by
  classical
  let f := subsetTensorCoordinates k (e v)
  have hf : f ≠ 0 := fun h ↦ hv (he
    ((subsetTensorCoordinates (ι := ι) (F := F) k).injective (by simpa only [map_zero] using h)))
  obtain ⟨S, hS⟩ := Function.ne_iff.mp hf
  refine (Finset.card_le_card ?_).trans (card_filter_swap_moves_subset_le p S)
  intro j hj
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro hfix; change powersetCard.map k (typeAPlaneSwap p j).toEmbedding S = S at hfix
  have hd := congrArg (fun x ↦ subsetTensorCoordinates k x S) (hD j v)
  rw [hm j, map_smul, map_smul, subsetTensorCoordinates_shift, Pi.smul_apply] at hd
  change (m j : ℂ) • f S =
    A j ((2 : ℂ) • f (powersetCard.map k (typeAPlaneSwap p j).toEmbedding S) - f S) at hd
  rw [hfix, two_smul, add_sub_cancel_right] at hd
  have hsq : A j (A j (f S)) = f S := by rw [← Module.End.mul_apply, hA, Module.End.one_apply]
  rw [← hd, map_smul, ← hd, smul_smul] at hsq
  have hunit := smul_left_injective ℂ hS (hsq.trans (one_smul ℂ (f S)).symm)
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 3)).mp (Finset.mem_filter.mp hj).2 with h | h <;>
    norm_num [h] at hunit

/-- The two-row polytabloid of degree $k+1$ changes each of the first
$k+1$ doubled weights of the spin factor by multiplication by $-3$.
All other doubled coordinates are preserved. -/
theorem exists_joint_weight_of_twoRow_tensor (hk : k + 1 ≤ r)
    (A : Fin r → Module.End ℂ F) (η : Fin r → ℤ) (x : F) (hx : x ≠ 0)
    (hη : ∀ j, A j x = (η j : ℂ) • x) :
    let E := twoRowDeletionKernel (ι := ι) k
    ∃ v : F ⊗[ℂ] E.toSubmodule, v ≠ 0 ∧ ∀ j : Fin r,
      TensorProduct.map (A j) ((2 : ℂ) • E.toRepresentation (typeAPlaneSwap p j) - 1) v =
        (((if j.val < k + 1 then -3 * η j else η j) : ℤ) : ℂ) • v := by
  let E := twoRowDeletionKernel (ι := ι) k
  obtain ⟨y, hy, hy'⟩ := exists_twoRowDeletionKernel_pair_eigenvector p hk
  refine ⟨x ⊗ₜ[ℂ] y, ?_, fun j ↦ ?_⟩
  · simpa only [TensorProduct.mk_apply, TensorProduct.tmul_zero] using
      (complex_tmul_left_injective hx).ne hy
  · rw [TensorProduct.map_tmul, hη]
    simp only [E, typeAPlaneSwap, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hy' j,
      TensorProduct.tmul_sub, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
    split_ifs <;> push_cast <;> module

/-- The doubled coordinate of absolute value three in the first $k$
positions and of absolute value one thereafter. In the even case only
the last position can have a negative sign. -/
def typeAGenuinePetiteDoubledWeight (r k : ℕ) (negativeLast : Bool) (j : Fin r) : ℤ :=
  (if negativeLast && decide (j.val + 1 = r) then -1 else 1) * (if j.val < k then 3 else 1)

end TensorWeights

section PositiveRoots
open Matrix

variable {J : Type*} [Fintype J] [DecidableEq J] {r : ℕ}
  {opp : J → J} (ho : Function.Involutive opp) (p : Fin r ↪ J)
  {h : J → ℝ} (hh : ∀ j, h (opp j) = -h j) (hpos : ∀ i, 0 < h (p i))

include hh hpos in
/-- The prescribed doubled weight is highest whenever every joint integral
weight satisfies the genuine petite coordinate and support bounds. -/
theorem pairedHighestWeight_of_doubledWeight_bounds
    {V : Type*} [AddCommGroup V] [Module ℂ V] {k : ℕ}
    (negativeLast : Bool) (hinj : Function.Injective h)
    (hsurj : ∀ j, 0 < h j → ∃ i, p i = j) (hanti : StrictAnti (h ∘ p))
    (heven : negativeLast = true → ∀ j, opp j ≠ j)
    (D : skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (Q : Fin r → Module.End ℂ V)
    (hQ : ∀ i, Q i = D ((2 : ℂ) • orthogonalPairingRootVector opp ho (p i) (p i)))
    (hbound : ∀ (m : Fin r → ℤ) (y : V), y ≠ 0 → (∀ i, Q i y = (m i : ℂ) • y) →
      (∀ i, |m i| = 1 ∨ |m i| = 3) ∧ (Finset.univ.filter fun i ↦ |m i| = 3).card ≤ k)
    (x : V) (hx : x ≠ 0)
    (hw : ∀ i, Q i x = (typeAGenuinePetiteDoubledWeight r k negativeLast i : ℂ) • x) :
    (∀ i, D (orthogonalPairingRootVector opp ho (p i) (p i)) x =
      ((typeAGenuinePetiteDoubledWeight r k negativeLast i : ℂ) / 2) • x) ∧
    ∀ u v, h v < h u → D (orthogonalPairingRootVector opp ho u v) x = 0 := by
  classical
  let w := typeAGenuinePetiteDoubledWeight r k negativeLast
  have habs (i : Fin r) : |w i| = if i.val < k then 3 else 1 := by
    simp only [w, typeAGenuinePetiteDoubledWeight, abs_mul]
    split_ifs <;> norm_num
  have hdom (i j : Fin r) (ht : h (p j) < h (p i)) : |w j| ≤ w i := by
    have hij : i < j := hanti.lt_iff_gt.mp ht
    have hl : i.val + 1 ≠ r := by have := j.isLt; change i.val < j.val at hij; omega
    have hs : (negativeLast && decide (i.val + 1 = r)) = false := by simp [hl]
    rw [habs]; simp only [w, typeAGenuinePetiteDoubledWeight, hs,
      Bool.false_eq_true, ↓reduceIte, one_mul]
    split_ifs <;> omega
  have hodd (y : J) (hy : opp y = y) (i : Fin r) : 0 ≤ w i := by
    cases he : negativeLast
    · simpa [w, typeAGenuinePetiteDoubledWeight, he] using
        (show (0 : ℤ) ≤ if i.val < k then 3 else 1 by split_ifs <;> norm_num)
    · exact (heven he y hy).elim
  have hkill (u v : J) (huv : h v < h u) (hsum : -h v < h u) :
      D (orthogonalPairingRootVector opp ho u v) x = 0 := by
    by_contra hne
    let X := D (orthogonalPairingRootVector opp ho u v)
    let d (i : Fin r) := orthogonalCoordinateSign p (opp ∘ p) i u -
      orthogonalCoordinateSign p (opp ∘ p) i v
    let m (i : Fin r) := w i + 2 * d i
    have hbracket (i : Fin r) :
        ⁅(2 : ℂ) • orthogonalPairingRootVector opp ho (p i) (p i),
          orthogonalPairingRootVector opp ho u v⁆ =
        ((2 * d i : ℤ) : ℂ) • orthogonalPairingRootVector opp ho u v := by
      simpa only [d, smul_lie, smul_smul, Int.cast_mul, Int.cast_ofNat] using
        congrArg (fun Y : skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp) ↦
          (2 : ℂ) • Y) (orthogonalPairingRootVector_diagonal_bracket ho p i u v)
    have hm (i : Fin r) : Q i (X x) = (m i : ℂ) • X x := by
      have hb : ⁅Q i, X⁆ = ((2 * d i : ℤ) : ℂ) • X := by
        rw [hQ]; change ⁅D _, D _⁆ = _
        rw [← D.map_lie, hbracket, map_smul]
      have hb' := DFunLike.congr_fun hb x
      change Q i (X x) - X (Q i x) = ((2 * d i : ℤ) : ℂ) • X x at hb'
      rw [hw, map_smul] at hb'
      change _ = ((w i + 2 * d i : ℤ) : ℂ) • _
      rw [Int.cast_add, add_smul, add_comm]; exact sub_eq_iff_eq_add.mp hb'
    obtain ⟨i, hi, hdi⟩ := orthogonalRootShift_dominant_coordinate p h hh hinj hpos hsurj
      w hdom hodd u v huv hsum
    change d i = 1 at hi
    change ∀ j, d j ≠ 0 → |w j| ≤ w i at hdi
    obtain ⟨hb, hc⟩ := hbound m (X x) hne hm
    have hn : 0 ≤ w i := (abs_nonneg (w i)).trans (hdi i (by rw [hi]; norm_num))
    have hwa := habs i
    rw [abs_of_nonneg hn] at hwa
    have hmi : m i = w i + 2 := by simp [m, hi]
    have hbi := hb i
    rw [hmi, abs_of_pos (by omega : 0 < w i + 2)] at hbi
    have hwi : w i = 1 := by omega
    have hik : ¬ i.val < k := by intro hlt; rw [if_pos hlt] at hwa; omega
    let a : Fin r := ⟨k, by have := i.isLt; omega⟩
    have hsub : insert i (Finset.Iio a) ⊆ Finset.univ.filter (fun j ↦ |m j| = 3) := by
      intro j hj; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp [m, hi, hwi]
      · have hjk : j.val < k := (show j < a from Finset.mem_Iio.mp hj)
        have hwj : |w j| = 3 := by rw [habs, if_pos hjk]
        have hdj : d j = 0 := by
          by_contra hne
          have h := hdi j hne; rw [hwj, hwi] at h; omega
        simpa only [m, hdj, mul_zero, add_zero] using hwj
    have hcard := Finset.card_le_card hsub
    have hna : i ∉ Finset.Iio a := by
      intro hmem
      have hlt : i < a := Finset.mem_Iio.mp hmem
      exact hik hlt
    rw [Finset.card_insert_of_notMem hna, Fin.card_Iio] at hcard
    change k + 1 ≤ (Finset.univ.filter fun j ↦ |m j| = 3).card at hcard
    omega
  constructor
  · intro i
    have hi := hw i
    rw [hQ, map_smul, LinearMap.smul_apply] at hi
    simpa only [smul_smul, div_eq_mul_inv, mul_comm] using
      (eq_inv_smul_iff₀ (by norm_num : (2 : ℂ) ≠ 0)).mpr hi
  · exact orthogonalPairing_positiveRoot_annihilation ho h hh hinj D x hkill

end PositiveRoots

set_option quotPrecheck false

section HighestWeightTransport

variable {L H K J V W : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [FiniteDimensional ℝ L] [TopologicalSpace H] {I : ModelWithCorners ℝ L H} [I.Boundaryless]
  [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K] [T2Space K]
  [Fintype J] [DecidableEq J] [AddCommGroup V] [Module ℂ V] [Module ℝ V]
  [IsScalarTower ℝ ℂ V] [AddCommGroup W] [Module ℂ W] [Module ℝ W]
  [IsScalarTower ℝ ℂ W] {r : ℕ}
  (b : Fin r ↪ J) (opp : J → J) (ho : Function.Involutive opp) (h : J → ℝ)
  (φ : (ℂ ⊗[ℝ] GroupLieAlgebra I K) ≃ₗ⁅ℂ⁆
    skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
  (hV : Module.Finite ℂ V) (μ : Representation ℂ K V)
  (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)

/-- The paired diagonal entries and the positive root vectors specify a
highest weight for the differentiated compact representation. The order
of the positive root vectors is given by the height function `h`. -/
abbrev HasPairedCompactHighestWeight (weight : Fin r → ℂ) : Prop :=
  HasDifferentialHighestWeight hV μ hμ (fun i ↦ φ.symm (orthogonalPairingRootVector opp ho (b i) (b i)))
    (fun i j ↦ φ.symm (orthogonalPairingRootVector opp ho i j)) (fun i j ↦ h j < h i) weight

/-- Transport of a highest weight along an equivalence of smooth
representations of the actual compact group. -/
theorem HasPairedCompactHighestWeight.of_equiv
    (hW : Module.Finite ℂ W) (ν : Representation ℂ K W)
    (hν : IsSmoothFiniteRepresentation (I := I) hW ν)
    (weight : Fin r → ℂ) (e : Representation.Equiv μ ν)
    (H : HasPairedCompactHighestWeight b opp ho h φ hV μ hμ weight) :
    HasPairedCompactHighestWeight b opp ho h φ hW ν hν weight :=
  HasDifferentialHighestWeight.of_equiv H hW ν hν e

end HighestWeightTransport

variable {L H K N J F : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  [TopologicalSpace H] {I : ModelWithCorners ℝ L H} [I.Boundaryless]
  [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K] [T2Space K]
  [Group N] [Fintype J] [DecidableEq J]
  [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]

variable {r k : ℕ}
local notation "E" => (twoRowDeletionKernel (ι := J) k).toSubmodule
local notation "V" => E ⊗[ℂ] F

local instance typeAPetiteHighestWeightCoefficientGroup : AddCommGroup ↥E := (E).addCommGroup

section PairedCoordinates

variable
  (hk : k + 1 ≤ r) (p : Fin r × Bool ↪ J) (b : Fin r ↪ J)
  (opp : J → J) (ho : Function.Involutive opp) (h : J → ℝ)
  (hh : ∀ j, h (opp j) = -h j) (hinj : Function.Injective h)
  (hpos : ∀ i, 0 < h (b i)) (hsurj : ∀ j, 0 < h j → ∃ i, b i = j)
  (hanti : StrictAnti (h ∘ b))
  (negativeLast : Bool) (heven : negativeLast = true → ∀ j, opp j ≠ j)
  (φ : (ℂ ⊗[ℝ] GroupLieAlgebra I K) ≃ₗ⁅ℂ⁆
    skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
  (M : Subgroup N) [M.Normal] (j : N →* K)
  (w : N ⧸ M ≃* Equiv.Perm J)
  (hF : Module.Finite ℂ F) (μ₀ : Representation ℂ K F)
  (hμ₀ : IsSmoothFiniteRepresentation (I := I) hF μ₀)

variable (hV : Module.Finite ℂ (↥((twoRowDeletionKernel (ι := J) k).toSubmodule) ⊗[ℂ] F))
variable (μ : Representation ℂ K (↥((twoRowDeletionKernel (ι := J) k).toSubmodule) ⊗[ℂ] F))

variable
  (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
  (hres : μ.comp j = normalizerTensorRepresentation M (μ₀.comp j)
    ((twoRowDeletionKernel (ι := J) k).toRepresentation.comp w.toMonoidHom))
  (γ : Fin r → ℝ → K) (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
  (h0 : ∀ i, γ i 0 = 1) (hadd : ∀ i s t, γ i (s + t) = γ i s * γ i t)
  (hperiod : ∀ i, γ i (4 * Real.pi) = 1)
  (hφ : ∀ i, φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := I) (γ i) (h0 i)) =
    orthogonalPairingRootVector opp ho (b i) (b i))
  (hlevel₀ : ∀ i a, (imaginaryFiniteRepresentationDifferential hF μ₀ hμ₀
    (rootCompactGenerator (I := I) (γ i) (h0 i))).HasEigenvalue a → ‖a‖ ≤ 1 / 2)
  (hlevel : ∀ i a, (imaginaryFiniteRepresentationDifferential hV μ hμ
    (rootCompactGenerator (I := I) (γ i) (h0 i))).HasEigenvalue a → ‖a‖ ≤ 2)
  (hg : ∀ i, μ (γ i (2 * Real.pi)) = -1)
  (hA : ∀ i, μ₀ (γ i Real.pi) * μ₀ (γ i Real.pi) = -1)
  (q : Fin r → N) (hq : ∀ i, j (q i) = γ i (Real.pi / 2))
  (hw : ∀ i, w (q i : N ⧸ M) = typeAPlaneSwap p i)

include b opp ho h hh hinj hpos hsurj hanti negativeLast heven φ hF μ₀ hμ₀ γ hγ h0 hadd hperiod
  hφ hlevel₀ hA in
/-- A pseudospherical compact extension, with the prescribed joint sign
on the lifted half rotations, has the spin or half-spin highest weight. -/
theorem typeAGenuinePetite_spin_highestWeight_of_pseudospherical
    (x : F) (hx : x ≠ 0)
    (hweight : ∀ i, (Complex.I • μ₀ (γ i Real.pi)) x =
      (if negativeLast = true ∧ i.val + 1 = r then (-1 : ℂ) else 1) • x) :
    let D := (complexifiedFiniteRepresentationLieHom hF μ₀ hμ₀).comp φ.symm.toLieHom
    (∀ i, D (orthogonalPairingRootVector opp ho (b i) (b i)) x =
      ((typeAGenuinePetiteDoubledWeight r 0 negativeLast i : ℂ) / 2) • x) ∧
    ∀ i l, h l < h i → D (orthogonalPairingRootVector opp ho i l) x = 0 := by
  classical
  intro D
  let B (i : Fin r) := orthogonalPairingRootVector opp ho (b i) (b i)
  let Q (i : Fin r) := D ((2 : ℂ) • B i)
  have hQ (i : Fin r) : Q i = Complex.I • μ₀ (γ i Real.pi) := by
    simp only [Q, B, map_smul, ← hφ i, D, LieHom.comp_apply,
      LieEquiv.coe_toLieHom, φ.symm_apply_apply, complexifiedFiniteRepresentationLieHom_apply,
      complexifiedFiniteRepresentationDifferential_tmul]
    have hd := (pseudospherical_differential_and_quarter_of_sq_eq_neg_one
      hF μ₀ hμ₀ (γ i) (hγ i) (h0 i) (hadd i) (hperiod i) (hlevel₀ i) (hA i)).1
    change (2 : ℂ) • (Complex.I • finiteRepresentationDifferential hF μ₀ hμ₀
      (rootCompactGenerator (I := I) (γ i) (h0 i))) = _
    rw [hd]
    module
  have hQ2 (i : Fin r) : Q i * Q i = 1 := by
    rw [hQ, smul_mul_smul_comm, Complex.I_mul_I, hA, neg_one_smul, neg_neg]
  have hxQ (i : Fin r) : Q i x = (typeAGenuinePetiteDoubledWeight r 0 negativeLast i : ℂ) • x := by
    rw [hQ, hweight]
    cases hε : negativeLast <;> by_cases hi : i.val + 1 = r <;>
      simp [typeAGenuinePetiteDoubledWeight, hε, hi]
  have hbounds (m : Fin r → ℤ) (y : F) (hy : y ≠ 0)
      (hm : ∀ i, Q i y = (m i : ℂ) • y) :
      (∀ i, |m i| = 1 ∨ |m i| = 3) ∧ (Finset.univ.filter fun i ↦ |m i| = 3).card ≤ 0 := by
    have habs (i : Fin r) : |m i| = 1 := by
      have he : Q i (Q i y) = y := by rw [← Module.End.mul_apply, hQ2, Module.End.one_apply]
      rw [hm i, map_smul, hm i, smul_smul] at he
      have hs : (m i) ^ 2 = 1 := by
        simpa only [pow_two] using (show m i * m i = (1 : ℤ) by
          exact_mod_cast smul_left_injective ℂ hy (he.trans (one_smul ℂ y).symm))
      rcases sq_eq_one_iff.mp hs with hi | hi <;> simp [hi]
    exact ⟨fun i ↦ Or.inl (habs i), by simp [habs]⟩
  exact pairedHighestWeight_of_doubledWeight_bounds ho b hh hpos negativeLast hinj hsurj hanti
    heven D Q (fun _ ↦ rfl) hbounds x hx hxQ

include hk p b opp ho h hh hinj hpos hsurj hanti negativeLast heven φ M j w hF μ₀ hμ₀ hV μ hμ
  hres γ hγ h0 hadd hperiod hφ hlevel₀ hlevel hg hA q hq hw in
/-- The highest weight of the nontrivial two-row normalizer tensor
extension, in the paired matrix coordinates for the compact Lie algebra.
The hypotheses give the actual rotation family and the sign eigenvector
of the pseudospherical factor. -/
theorem typeAGenuinePetite_highestWeight_of_normalizerTensor_extension
    (x : F) (hx : x ≠ 0)
    (hweight : ∀ i, (Complex.I • μ₀ (γ i Real.pi)) x =
      (if (i.val < k + 1) ≠ (negativeLast = true ∧ i.val + 1 = r) then (-1 : ℂ) else 1) • x) :
    let D := (complexifiedFiniteRepresentationLieHom hV μ hμ).comp φ.symm.toLieHom
    ∃ v : V, v ≠ 0 ∧ (∀ i, D (orthogonalPairingRootVector opp ho (b i) (b i)) v =
        ((typeAGenuinePetiteDoubledWeight r (k + 1) negativeLast i : ℂ) / 2) • v) ∧
      ∀ i l, h l < h i → D (orthogonalPairingRootVector opp ho i l) v = 0 := by
  classical
  intro D
  let B (i : Fin r) := orthogonalPairingRootVector opp ho (b i) (b i)
  let Z (i : Fin r) := rootCompactGenerator (I := I) (γ i) (h0 i)
  let Q (i : Fin r) := (2 : ℂ) • imaginaryFiniteRepresentationDifferential hV μ hμ (Z i)
  let A (i : Fin r) : Module.End ℂ F := Complex.I • μ₀ (γ i Real.pi)
  have hB (i : Fin r) : D (B i) = imaginaryFiniteRepresentationDifferential hV μ hμ (Z i) := by
    simpa only [D, B, Z, LieHom.comp_apply, ← hφ i, LieEquiv.coe_toLieHom,
      φ.symm_apply_apply, complexifiedFiniteRepresentationLieHom_apply,
      imaginaryFiniteRepresentationDifferential]
  have hQD (i : Fin r) : Q i = D ((2 : ℂ) • B i) := by rw [map_smul, hB]
  have hA' (i : Fin r) : A i * A i = 1 := by
    simp only [A, smul_mul_smul_comm, Complex.I_mul_I, hA, neg_one_smul, neg_neg]
  let e := TensorProduct.comm ℂ E F
  have hQ (i : Fin r) (v : V) : e (Q i v) = TensorProduct.map (A i)
        ((2 : ℂ) • (twoRowDeletionKernel (ι := J) k).toRepresentation (typeAPlaneSwap p i) - 1)
        (e v) := by
    have hs : (q i : N ⧸ M) ^ 2 = 1 := by
      apply w.injective; rw [map_pow, map_one, hw, pow_two]; exact Equiv.swap_mul_self _ _
    have hd := petite_normalizerTensor_rotation_differential M j _ hF μ₀ hμ₀
      hV μ hμ hres (γ i) (hγ i) (h0 i) (hadd i) (hperiod i) (hlevel₀ i)
      (hlevel i) (hg i) (hA i) (q i) (hq i) hs
    change e.toLinearMap (Q i v) = TensorProduct.map (A i)
      ((2 : ℂ) • (twoRowDeletionKernel (ι := J) k).toRepresentation (typeAPlaneSwap p i) - 1)
      (e.toLinearMap v)
    induction v using TensorProduct.induction_on with
    | zero =>
      rw [(Q i).map_zero, e.toLinearMap.map_zero, (TensorProduct.map _ _).map_zero]
    | tmul u v =>
      change e.toLinearMap ((2 : ℂ) • (Complex.I • finiteRepresentationDifferential hV μ hμ
        (Z i) (u ⊗ₜ[ℂ] v))) = _
      rw [hd]
      simp only [e, LinearEquiv.coe_coe, A, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hw,
        Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        map_sub, map_smul, TensorProduct.comm_tmul, TensorProduct.map_tmul,
        TensorProduct.tmul_sub, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
        smul_sub, smul_smul]
      module
    | add u v hu hv => simp only [map_add, hu, hv]
  have hlevels (m : Fin r → ℤ) (v : V) (hv : v ≠ 0) (hm : ∀ i, Q i v = (m i : ℂ) • v)
      (i : Fin r) : |m i| = 1 ∨ |m i| = 3 := by
    have hmi := hm i
    let T := imaginaryFiniteRepresentationDifferential hV μ hμ
      (rootCompactGenerator (I := I) (γ i) (h0 i))
    change (2 : ℂ) • T v = _ at hmi
    have hAv : T v = (((m i) : ℂ) / 2) • v := by
      simpa only [smul_smul, div_eq_mul_inv, mul_comm] using
        (eq_inv_smul_iff₀ (by norm_num : (2 : ℂ) ≠ 0)).mpr hmi
    have heig := Module.End.hasEigenvalue_of_hasEigenvector
      (f := T) ⟨Module.End.mem_eigenspace_iff.mpr hAv, hv⟩
    exact odd_int_half_norm_cases (m i)
      (odd_doubled_weight_of_genuine_rotation hV μ hμ (γ i) (hγ i) (h0 i)
        (hadd i) (hg i) (m i) heig) ((hlevel i) _ heig)
  let P₀ := twoRowDeletionKernel (ι := J) k
  let inc := TensorProduct.map (LinearMap.id : F →ₗ[ℂ] F) P₀.toSubmodule.subtype
  let f := inc.comp e.toLinearMap
  have hf : Function.Injective f :=
    (TensorProduct.map_injective_of_flat_flat _ _ Function.injective_id
      Subtype.val_injective).comp e.injective
  have hinc (j : Fin r) (v : F ⊗[ℂ] P₀.toSubmodule) :
      inc (TensorProduct.map (A j) ((2 : ℂ) • P₀.toRepresentation (typeAPlaneSwap p j) - 1) v) =
        TensorProduct.map (A j)
          ((2 : ℂ) • unsignedSubsetRepresentation (k + 1) (typeAPlaneSwap p j) - 1) (inc v) := by
    change (inc.comp (TensorProduct.map _ _)) v = ((TensorProduct.map _ _).comp inc) v
    simp only [inc, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id]
    rfl
  have hfD (j : Fin r) (v : V) : f (Q j v) = TensorProduct.map (A j)
        ((2 : ℂ) • unsignedSubsetRepresentation (k + 1) (typeAPlaneSwap p j) - 1) (f v) := by
    change inc (e (Q j v)) = _; rw [hQ, hinc]
    rfl
  let η (j : Fin r) : ℤ := if (j.val < k + 1) ≠ (negativeLast = true ∧ j.val + 1 = r) then -1 else 1
  have hη (j : Fin r) : A j x = (η j : ℂ) • x := by
    simpa only [η, apply_ite, Int.cast_neg, Int.cast_one] using hweight j
  obtain ⟨y, hy, hy'⟩ := exists_joint_weight_of_twoRow_tensor p hk A η x hx hη
  let v := e.symm y
  have hv : v ≠ 0 := fun h ↦ hy
    ((e.apply_symm_apply y).symm.trans ((congrArg e h).trans e.toLinearMap.map_zero))
  have heq (j : Fin r) : (if j.val < k + 1 then -3 * η j else η j) =
        typeAGenuinePetiteDoubledWeight r (k + 1) negativeLast j := by
    cases hneg : negativeLast <;> by_cases hlast : j.val + 1 = r <;>
      by_cases hj : j.val < k + 1 <;>
      norm_num [η, typeAGenuinePetiteDoubledWeight, hneg, hlast, hj] <;> omega
  have hvQ (j : Fin r) : Q j v = (typeAGenuinePetiteDoubledWeight r (k + 1) negativeLast j : ℂ) • v := by
    apply e.injective; rw [hQ, map_smul, show e v = y from e.apply_symm_apply _, hy' j, heq]
  obtain ⟨hvD, hvU⟩ := pairedHighestWeight_of_doubledWeight_bounds ho b hh hpos
    negativeLast hinj hsurj hanti heven D Q hQD (fun m y hy hm ↦
      ⟨hlevels m y hy hm, card_large_weight_le_of_subset_tensor p Q A hA' f hf hfD m y hy hm⟩)
    v hv hvQ
  exact ⟨v, hv, hvD, hvU⟩

end PairedCoordinates

end GenuineTensorHighestWeights

end Langlands.RealCoveringGroups
