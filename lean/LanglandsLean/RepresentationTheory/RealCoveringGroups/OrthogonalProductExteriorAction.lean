import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorSignInvariants
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SignedSubsetRepresentations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TwoRowPolytabloids

/-! # Simultaneous signed permutations on a product of orthogonal exterior powers

The home node is `unitary_shimura.orthogonal_product_split_diagonal`.
-/

noncomputable section

open Matrix Module Set
open scoped BigOperators TensorProduct

namespace Langlands.RealCoveringGroups

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "e[" k "]" => Basis.exteriorPower k (Pi.basisFun ℂ J)
local notation "b[" k "]" => Basis.tensorProduct (e[k]) (e[k])

/-- On the diagonal basis tensor of two exterior powers, a pair of
signed permutations with a common underlying permutation acts by the
product of the two column signs on the original subset.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem exteriorTensor_signedPair_diagonal (k : ℕ) (σ : Equiv.Perm J)
    (d c : J → ℤˣ) (A B : Module.End ℂ (J → ℂ))
    (hA : ∀ i, A (Pi.basisFun ℂ J i) = ((d i : ℤ) : ℂ) • Pi.basisFun ℂ J (σ i))
    (hB : ∀ i, B (Pi.basisFun ℂ J i) = ((c i : ℤ) : ℂ) • Pi.basisFun ℂ J (σ i))
    (S : powersetCard J k) :
    let T := powersetCard.map k σ.toEmbedding S
    TensorProduct.map (exteriorPower.map k A) (exteriorPower.map k B) (b[k] (S, S)) =
      subsetSign (d * c) S.val • (b[k] (T, T)) := by
  intro T
  obtain ⟨ε, hε⟩ := exteriorPower_monomial_basis_commonSign k σ S
  have hsign : ((ε : ℤ) : ℂ) * ((ε : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or ε with h | h <;> norm_num [h]
  have hcoef : ((∏ i ∈ S.val, ((d i : ℤ) : ℂ)) * ((ε : ℤ) : ℂ)) *
      ((∏ i ∈ S.val, ((c i : ℤ) : ℂ)) * ((ε : ℤ) : ℂ)) = subsetSign (d * c) S.val := by
    rw [mul_mul_mul_comm, hsign, mul_one, ← Finset.prod_mul_distrib]
    simp [subsetSign, Pi.mul_apply, Units.val_mul, Int.cast_mul]
  simp only [Basis.tensorProduct_apply', TensorProduct.map_tmul, hε _ A hA, hε _ B hB,
    TensorProduct.smul_tmul_smul, hcoef]
  rfl

/-- Diagonal exterior tensor coordinates intertwine the simultaneous
signed-column action with the signed subset action on their products.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem exteriorTensorDiagonal_intertwines_signedPair (k : ℕ) (σ : Equiv.Perm J)
    (d c : J → ℤˣ) (A B : Module.End ℂ (J → ℂ))
    (hA : ∀ i, A (Pi.basisFun ℂ J i) = ((d i : ℤ) : ℂ) • Pi.basisFun ℂ J (σ i))
    (hB : ∀ i, B (Pi.basisFun ℂ J i) = ((c i : ℤ) : ℂ) • Pi.basisFun ℂ J (σ i)) :
    let g : SignedPermutation J := ⟨fun j ↦ d (σ.symm j) * c (σ.symm j), σ⟩
    (exteriorTensorDiagonal k).comp
      (TensorProduct.map (exteriorPower.map k A) (exteriorPower.map k B)) =
      (signedSubsetRepresentation k g).comp (exteriorTensorDiagonal k) := by
  classical
  intro g
  let P := subsetPermutation k σ
  have hsign (S : powersetCard J k) :
      subsetSign (d * c) S.val = subsetSign g.left (P S).val := by
    change _ = ∏ i ∈ S.val.map σ.toEmbedding, ((g.left i : ℤ) : ℂ)
    rw [Finset.prod_map]
    simp [subsetSign, g, Pi.mul_apply]
  have hdiag (S T R : powersetCard J k) :
      exteriorTensorDiagonal k (b[k] (S, T)) R = if (S, T) = (R, R) then 1 else 0 := by
    simp only [exteriorTensorDiagonal, LinearMap.pi_apply, Basis.coord_apply,
      Basis.repr_self, Finsupp.single_apply]
  apply (b[k]).ext
  rintro ⟨S, T⟩
  funext R
  change exteriorTensorDiagonal k
    (TensorProduct.map (exteriorPower.map k A) (exteriorPower.map k B) (b[k] (S, T))) R =
      subsetSign g.left R.val * exteriorTensorDiagonal k (b[k] (S, T)) (P.symm R)
  have hm (U V : powersetCard J k) : (P U, P V) = (R, R) ↔
      (U, V) = (P.symm R, P.symm R) := by
    simp only [Prod.mk.injEq, Equiv.eq_symm_apply]
  by_cases hST : S = T
  · subst T
    have hbasis := exteriorTensor_signedPair_diagonal k σ d c A B hA hB S
    change TensorProduct.map (exteriorPower.map k A) (exteriorPower.map k B) (b[k] (S, S)) =
      subsetSign (d * c) S.val • b[k] (P S, P S) at hbasis
    rw [hbasis, hsign, map_smul, Pi.smul_apply, smul_eq_mul, hdiag, hdiag]
    by_cases h : (P S, P S) = (R, R)
    · have hR : P S = R := congrArg Prod.fst h
      rw [if_pos h, if_pos ((hm S S).mp h), hR]
    · rw [if_neg h, if_neg (mt (hm S S).mpr h), mul_zero, mul_zero]
  · obtain ⟨u, _, hu⟩ := exteriorPower_signedPermutation_basis k σ d A hA S
    obtain ⟨v, _, hv⟩ := exteriorPower_signedPermutation_basis k σ c B hB T
    have hne : (P S, P T) ≠ (R, R) := fun h ↦
      hST (P.injective ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm))
    have hoff : TensorProduct.map (exteriorPower.map k A) (exteriorPower.map k B) (b[k] (S, T)) =
        (u * v) • b[k] (P S, P T) := by
      simp only [Basis.tensorProduct_apply', TensorProduct.map_tmul, hu, hv,
        TensorProduct.smul_tmul_smul]
      rfl
    rw [hoff, map_smul, Pi.smul_apply, smul_eq_mul, hdiag, hdiag,
      if_neg hne, if_neg (mt (hm S T).mpr hne), mul_zero, mul_zero]

end Langlands.RealCoveringGroups
