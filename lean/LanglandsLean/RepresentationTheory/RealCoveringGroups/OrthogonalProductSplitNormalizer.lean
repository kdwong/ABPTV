import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductSplitDiagonal
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SignedCoordinateAction
import Mathlib.GroupTheory.GroupAction.FixingSubgroup

/-! # The signed Weyl action of a compact orthogonal product

The home node is `unitary_shimura.orthogonal_product_split_diagonal`.
-/

noncomputable section

open Matrix Module Set Representation
open scoped Pointwise

namespace Langlands.RealCoveringGroups

variable {J T : Type*} [Fintype J] [Fintype T] [DecidableEq J] [DecidableEq T]

local notation "O[" I "]" => (Matrix.specialOrthogonalGroup I ℝ : Type _)
local notation "K" => (O[T] × O[J])
local notation "R" => Matrix T J ℝ

local instance orthogonalProductBlockMulAction : MulAction K R where
  smul g X := g.1.val * X * g.2.valᵀ
  one_smul X := by
    change (1 : Matrix T T ℝ) * X * (1 : Matrix J J ℝ)ᵀ = X
    simp
  mul_smul g h X := by
    change (g.1.val * h.1.val) * X * (g.2.val * h.2.val)ᵀ =
      g.1.val * (h.1.val * X * h.2.valᵀ) * g.2.valᵀ
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- The normalizer in the compact orthogonal product is the stabilizer
of the subspace of split diagonal directions under the product action.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
def orthogonalProductSplitNormalizer (e : J ↪ T) : Subgroup K :=
  MulAction.stabilizer K (Set.range (orthogonalProductSplitDiagonal e))

local notation "N" => orthogonalProductSplitNormalizer

omit [Fintype J] [Fintype T] [DecidableEq J] in
private theorem orthogonalProductSplitDiagonal_injective (e : J ↪ T) :
    Function.Injective (orthogonalProductSplitDiagonal e) := by
  intro t u h
  funext j
  have he := congrArg (fun X : R ↦ X (e j) j) h
  simpa [orthogonalProductSplitDiagonal] using he

private theorem orthogonalProduct_transpose_mul (g : O[J]) : g.valᵀ * g.val = 1 :=
  (Matrix.mem_orthogonalGroup_iff' J ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp g.property).1

/-- An element of the compact product normalizes the split directions
exactly when the two families of shared columns are signed columns
for one permutation.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem orthogonalProduct_mem_splitNormalizer_iff (e : J ↪ T) (g : K) :
    g ∈ N e ↔
    ∃ (σ : Equiv.Perm J) (d c : J → ℤˣ),
      (∀ a j, g.1.val a (e j) = if a = e (σ j) then ((d j : ℤ) : ℝ) else 0) ∧
      ∀ b j, g.2.val b j = if b = σ j then ((c j : ℤ) : ℝ) else 0 := by
  classical
  rw [orthogonalProductSplitNormalizer, MulAction.mem_stabilizer_iff]
  constructor
  · intro hg
    apply (orthogonalProduct_preserves_splitDiagonal_iff e g.1.val g.2.val
      (orthogonalProduct_transpose_mul g.1) (orthogonalProduct_transpose_mul g.2)).mp
    intro t a b hab
    have hz : g • orthogonalProductSplitDiagonal e t ∈ Set.range (orthogonalProductSplitDiagonal e) := by
      rw [← hg]
      exact Set.smul_mem_smul_set ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := hz
    rw [← show orthogonalProductSplitDiagonal e s =
      g.1.val * orthogonalProductSplitDiagonal e t * g.2.valᵀ from hs]
    exact if_neg hab
  · rintro ⟨σ, d, c, h₁, h₂⟩
    let m (j : J) := ((d j : ℤ) : ℝ) * ((c j : ℤ) : ℝ)
    have hm (j : J) : m j ≠ 0 := mul_ne_zero
      (Int.cast_ne_zero.mpr (Units.ne_zero (d j))) (Int.cast_ne_zero.mpr (Units.ne_zero (c j)))
    ext X
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨Y, ⟨t, rfl⟩, rfl⟩
      exact ⟨_, (orthogonalProduct_splitDiagonal_action_of_signedColumns e
        g.1.val g.2.val σ d c h₁ h₂ t).symm⟩
    · rintro ⟨t, rfl⟩
      let u (j : J) := (m j)⁻¹ * t (σ j)
      refine ⟨orthogonalProductSplitDiagonal e u, ⟨u, rfl⟩, ?_⟩
      change g.1.val * orthogonalProductSplitDiagonal e u * g.2.valᵀ = _
      rw [orthogonalProduct_splitDiagonal_action_of_signedColumns e g.1.val g.2.val σ d c h₁ h₂ u]
      congr 1
      funext j
      change m (σ.symm j) * ((m (σ.symm j))⁻¹ * t (σ (σ.symm j))) = t j
      rw [σ.apply_symm_apply, ← mul_assoc, mul_inv_cancel₀ (hm _), one_mul]

private theorem exists_orthogonalProduct_signedCoordinateAction (e : J ↪ T) (g : N e) :
    ∃ w : SignedPermutation J, ∀ t : J → ℝ,
      g.val • orthogonalProductSplitDiagonal e t =
        orthogonalProductSplitDiagonal e (signedCoordinateRepresentation w t) := by
  obtain ⟨σ, d, c, h₁, h₂⟩ := (orthogonalProduct_mem_splitNormalizer_iff e g.val).mp g.property
  refine ⟨⟨fun j ↦ d (σ.symm j) * c (σ.symm j), σ⟩, fun t ↦ ?_⟩
  change g.val.1.val * orthogonalProductSplitDiagonal e t * g.val.2.valᵀ = _
  rw [orthogonalProduct_splitDiagonal_action_of_signedColumns e g.val.1.val g.val.2.val σ d c h₁ h₂ t]
  congr 1
  funext j
  simp only [signedCoordinateRepresentation_apply, Units.val_mul, Int.cast_mul]

/-- The Weyl action of the normalizer on the split directions is a
homomorphism to signed permutations.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
def orthogonalProductSplitWeylAction (e : J ↪ T) : N e →* SignedPermutation J where
  toFun g := Classical.choose (exists_orthogonalProduct_signedCoordinateAction e g)
  map_one' := by
    apply signedCoordinateRepresentation_injective
    apply LinearMap.ext
    intro t
    apply orthogonalProductSplitDiagonal_injective e
    have h := Classical.choose_spec (exists_orthogonalProduct_signedCoordinateAction e 1) t
    change (1 : K) • orthogonalProductSplitDiagonal e t = _ at h
    rw [one_smul] at h
    simpa only [map_one, Module.End.one_apply] using h.symm
  map_mul' g h := by
    apply signedCoordinateRepresentation_injective
    apply LinearMap.ext
    intro t
    rw [map_mul, Module.End.mul_apply]
    apply orthogonalProductSplitDiagonal_injective e
    rw [← Classical.choose_spec (exists_orthogonalProduct_signedCoordinateAction e (g * h)) t]
    rw [← Classical.choose_spec (exists_orthogonalProduct_signedCoordinateAction e g) _,
      ← Classical.choose_spec (exists_orthogonalProduct_signedCoordinateAction e h) t]
    exact mul_smul g.val h.val _

/-- The signed Weyl action is characterized by its action on the
split diagonal directions.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem orthogonalProductSplitWeylAction_apply (e : J ↪ T) (g : N e) (t : J → ℝ) :
    g.val.1.val * orthogonalProductSplitDiagonal e t * g.val.2.valᵀ =
      orthogonalProductSplitDiagonal e (signedCoordinateRepresentation
        (orthogonalProductSplitWeylAction e g) t) :=
  Classical.choose_spec (exists_orthogonalProduct_signedCoordinateAction e g) t

/-- On a simultaneous signed permutation, the signed Weyl action has
the same permutation and the product of the two column signs.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem orthogonalProductSplitWeylAction_eq_of_signedColumns (e : J ↪ T) (g : N e)
    (σ : Equiv.Perm J) (d c : J → ℤˣ)
    (h₁ : ∀ a j, g.val.1.val a (e j) = if a = e (σ j) then ((d j : ℤ) : ℝ) else 0)
    (h₂ : ∀ b j, g.val.2.val b j = if b = σ j then ((c j : ℤ) : ℝ) else 0) :
    orthogonalProductSplitWeylAction e g = ⟨fun j ↦ d (σ.symm j) * c (σ.symm j), σ⟩ := by
  apply signedCoordinateRepresentation_injective
  apply LinearMap.ext
  intro t
  apply orthogonalProductSplitDiagonal_injective e
  rw [← orthogonalProductSplitWeylAction_apply,
    orthogonalProduct_splitDiagonal_action_of_signedColumns e g.val.1.val g.val.2.val σ d c h₁ h₂ t]
  congr 1
  funext j
  simp only [signedCoordinateRepresentation_apply, Units.val_mul, Int.cast_mul]

/-- The kernel of the signed Weyl action is the pointwise centralizer
of the split directions, whose shared columns have matching signs.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem orthogonalProductSplitWeylAction_mem_ker_iff (e : J ↪ T) (g : N e) :
    g ∈ (orthogonalProductSplitWeylAction e).ker ↔
    ∃ d : J → ℤˣ,
      (∀ a j, g.val.1.val a (e j) = if a = e j then ((d j : ℤ) : ℝ) else 0) ∧
      ∀ b j, g.val.2.val b j = if b = j then ((d j : ℤ) : ℝ) else 0 := by
  rw [← orthogonalProduct_centralizes_splitDiagonal_iff e g.val.1.val g.val.2.val
    (orthogonalProduct_transpose_mul g.val.1) (orthogonalProduct_transpose_mul g.val.2)]
  change orthogonalProductSplitWeylAction e g = 1 ↔ _
  constructor
  · intro h t
    rw [orthogonalProductSplitWeylAction_apply, h, map_one, Module.End.one_apply]
  · intro h
    apply signedCoordinateRepresentation_injective
    rw [map_one]
    apply LinearMap.ext
    intro t
    apply orthogonalProductSplitDiagonal_injective e
    exact (orthogonalProductSplitWeylAction_apply e g t).symm.trans (h t)

end Langlands.RealCoveringGroups
