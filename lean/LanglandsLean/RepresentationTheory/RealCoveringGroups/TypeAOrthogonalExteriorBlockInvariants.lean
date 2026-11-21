import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalBlockSubgroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalExteriorRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorOrbitWeyl

/-! # Vanishing of smaller block invariants in an orthogonal exterior orbit -/

noncomputable section

open Matrix Module Set
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "M" => Matrix J J ℝ
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "W[" k "]" => (⋀[ℂ]^k (J → ℂ))
local notation "V[" k "]" => (W[k] ⊗[ℂ] W[k])
local notation "E[" k "]" => typeAOrthogonalExteriorTensorRepresentation (J := J) k
local notation "b[" k "]" =>
  Basis.tensorProduct (Basis.exteriorPower k (Pi.basisFun ℂ J))
    (Basis.exteriorPower k (Pi.basisFun ℂ J))

private theorem typeAOrthogonalSigns_complexMatrix (d : J → ℤˣ) :
    ((typeAOrthogonalSigns d).val.val : M).map (algebraMap ℝ ℂ) =
      Matrix.diagonal (fun i ↦ ((d i : ℤ) : ℂ)) := by
  change (Matrix.diagonal (fun i ↦ ((d i : ℤ) : ℝ))).map (algebraMap ℝ ℂ) = _
  rw [Matrix.diagonal_map (map_zero _)]
  congr 1

private theorem typeAOrthogonalPermutation_coordinateBasis (σ : Equiv.Perm J) (i : J) :
    (((typeAOrthogonalPermutation σ).val.val : M).map (algebraMap ℝ ℂ)).toLin'
      (Pi.basisFun ℂ J i) = Pi.basisFun ℂ J (σ i) := by
  ext j
  rw [Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    Matrix.map_apply, typeAOrthogonalPermutation_entry]
  by_cases h : j = σ i <;> simp [h]

private def typeABlockPermutations (A : Finset J) : Subgroup (Equiv.Perm J) where
  carrier := {σ | ∀ i : J, σ i ∈ A ↔ i ∈ A}
  one_mem' := fun _ ↦ Iff.rfl
  mul_mem' := by
    intro σ τ hσ hτ i
    change σ (τ i) ∈ A ↔ i ∈ A
    exact (hσ (τ i)).trans (hτ i)
  inv_mem' := fun {σ} hσ i ↦ by
    change (σ.symm i) ∈ A ↔ i ∈ A
    simpa only [σ.apply_symm_apply] using (hσ (σ.symm i)).symm

omit [Fintype J] in
private theorem swap_mem_typeABlockPermutations (A : Finset J) (a b : J)
    (ha : a ∉ A) (hb : b ∉ A) : Equiv.swap a b ∈ typeABlockPermutations A := by
  intro i
  by_cases h₁ : i = a
  · subst i
    rw [Equiv.swap_apply_left]
    exact iff_of_false hb ha
  · by_cases h₂ : i = b
    · subst i
      rw [Equiv.swap_apply_right]
      exact iff_of_false ha hb
    · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- A paired isotropic orthogonal orbit span has no fixed vector under
the orthogonal subgroup of two coordinate blocks if one block has size
less than the exterior degree.

Blueprint: unitary_shimura.type_a_orthogonal_exterior_block_invariants
-/
theorem eq_zero_of_typeAOrthogonalExteriorOrbit_blockFixed
    (A : Finset J) (k : ℕ) (hA : A.card < k + 1) (hcard : 2 * (k + 1) ≤ Fintype.card J)
    (p : Fin (k + 1) × Bool ↪ J) (c : Fin (k + 1) → ℂ) (hc : ∀ i, c i * c i = -1)
    (x : V[k + 1])
    (hx : x ∈ Submodule.span ℂ (range fun g : K ↦ E[k + 1] g
      (coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c)))
    (hfix : ∀ g : K, g ∈ typeAOrthogonalBlockSubgroup A → E[k + 1] g x = x) : x = 0 := by
  let f := exteriorTensorDiagonal (k + 1) x
  have hf : f ∈ LinearMap.ker (subsetDeletion k) :=
    typeAOrthogonalExteriorOrbitSpan_le_comap_subsetDeletion k p c hc hx
  have hdiag (d : J → ℤˣ) :
      let T := exteriorPower.map (k + 1) (Matrix.diagonal fun i ↦ ((d i : ℤ) : ℂ)).toLin'
      TensorProduct.map T T x = x := by
    have h := hfix (typeAOrthogonalSigns d) (typeAOrthogonalSigns_mem_block A d)
    let T := exteriorPower.map (k + 1)
      (((typeAOrthogonalSigns d).val.val : M).map (algebraMap ℝ ℂ)).toLin'
    change TensorProduct.map T T x = x at h
    simpa only [T, typeAOrthogonalSigns_complexMatrix] using h
  have hsupport := (exteriorTensor_fixed_all_diagonal_signs_iff (k + 1) x).mp hdiag
  let G := typeABlockPermutations A
  have hperm (σ : G) : unsignedSubsetRepresentation (k + 1) σ.val f = f := by
    let g := typeAOrthogonalPermutation σ.val
    let T := ((g.val.val : M).map (algebraMap ℝ ℂ)).toLin'
    have hb (i : J) : T (Pi.basisFun ℂ J i) =
        (((1 : ℤˣ) : ℤ) : ℂ) • Pi.basisFun ℂ J (σ.val i) := by
      simpa only [Units.val_one, Int.cast_one, one_smul] using
        typeAOrthogonalPermutation_coordinateBasis σ.val i
    have he := exteriorTensorDiagonal_intertwines_signedPermutation
      (k + 1) σ.val (fun _ ↦ 1) T hb x
    change exteriorTensorDiagonal (k + 1) (E[k + 1] g x) =
      unsignedSubsetRepresentation (k + 1) σ.val f at he
    rw [hfix g (typeAOrthogonalPermutation_mem_block A σ.val σ.property)] at he
    exact he.symm
  have hz : f = 0 := eq_zero_of_twoRowDeletionInvariant_of_card_lt A hA hcard G
    (swap_mem_typeABlockPermutations A) f hf hperm
  have hzero : b[k + 1].repr (0 : V[k + 1]) = 0 :=
    LinearEquiv.map_zero b[k + 1].repr
  apply b[k + 1].repr.injective
  rw [hzero]
  apply Finsupp.ext
  rintro ⟨S, T⟩
  change b[k + 1].repr x (S, T) = 0
  by_cases hST : S = T
  · subst T
    exact congrFun hz S
  · by_contra hn
    exact hST (hsupport (S, T) hn)

end Langlands.RealCoveringGroups
