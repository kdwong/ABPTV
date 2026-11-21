import Mathlib.Data.Set.PowersetCard

/-! # Permutations of subsets of fixed cardinality

The induced permutation is shared by signed subset representations and
the permutation representations used in the polytabloid arguments.
-/

noncomputable section

open Set

namespace Langlands.RealCoveringGroups

variable {ι : Type*}

/-- The permutation of subsets of cardinality `j` induced by a permutation
of their elements: a subset is sent to its image under `σ`.

Blueprint: unitary_shimura.subset_permutation
-/
def subsetPermutation (j : ℕ) (σ : Equiv.Perm ι) : Equiv.Perm (powersetCard ι j) where
  toFun := powersetCard.map j σ.toEmbedding
  invFun := powersetCard.map j σ.symm.toEmbedding
  left_inv S := by
    apply Subtype.ext
    have h : σ.toEmbedding.trans σ.symm.toEmbedding = Function.Embedding.refl ι := by
      ext i
      exact σ.symm_apply_apply i
    simp only [powersetCard.val_map, Finset.map_map, h, Finset.map_refl]
  right_inv S := by
    apply Subtype.ext
    have h : σ.symm.toEmbedding.trans σ.toEmbedding = Function.Embedding.refl ι := by
      ext i
      exact σ.apply_symm_apply i
    simp only [powersetCard.val_map, Finset.map_map, h, Finset.map_refl]

end Langlands.RealCoveringGroups
