import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalSphericalMultiplicityTransport

/-! # The compact normalizer quotient for the image of an injected compact group -/

noncomputable section

open Matrix

namespace Langlands.RealCoveringGroups

variable {G K J T W : Type*} [Group G] [Group K] [Group W]
  [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]

local notation "SO[" I "]" => (Matrix.specialOrthogonalGroup I ℝ : Type _)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The compact normalizer quotient for the image of the compact inclusion
is identified by projecting the original compact representatives.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem exists_orthogonalProductCompactWeylEquiv_of_range_preimage
    (A : Subgroup G) (e : J ↪ T) (f : G →* (Matrix (T ⊕ J) (T ⊕ J) ℝ)ˣ)
    (hmem : ∀ x : G, x ∈ A ↔
      (f x : Matrix (T ⊕ J) (T ⊕ J) ℝ) ∈ orthogonalSplitCartanMatrices e)
    (hdir : ∀ t : J → ℝ, ∃ a : A,
      (f a.val : Matrix (T ⊕ J) (T ⊕ J) ℝ).toBlocks₁₂ = orthogonalProductSplitDiagonal e t)
    (j : K →* G) (hj : Function.Injective j)
    (c : K →* (SO[T] × SO[J])) (hc : Function.Surjective c)
    (hblock : ∀ k : K, (f (j k) : Matrix (T ⊕ J) (T ⊕ J) ℝ) =
      orthogonalProductBlockMatrix (c k))
    (w : orthogonalProductSplitNormalizer e →* W)
    (hwker : ∀ n, w n = 1 ↔
      orthogonalProductBlockMatrix n.val ∈ orthogonalSplitCartanMatrices e) :
    let L := j.range ⊓ Subgroup.normalizer (A : Set G)
    let N := orthogonalProductSplitNormalizer e
    ∃ (c' : j.range →* (SO[T] × SO[J]))
      (q : L ⧸ A.subgroupOf L ≃* N ⧸ w.ker),
      Function.Surjective c' ∧ (∀ k : K, c' (j.rangeRestrict k) = c k) ∧
      (∀ a : j.range, (f a.val : Matrix (T ⊕ J) (T ⊕ J) ℝ) =
        orthogonalProductBlockMatrix (c' a)) ∧
      ∀ (g : L) (n : N) (k : K), j k = g.val → c k = n.val →
        q (QuotientGroup.mk g) = QuotientGroup.mk n := by
  intro L N
  let E : K ≃* j.range := MulEquiv.ofBijective j.rangeRestrict
    ⟨fun _ _ h ↦ hj (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  let c' := c.comp E.symm.toMonoidHom
  have hc' : Function.Surjective c' := hc.comp E.symm.surjective
  have hbc' (a : j.range) : (f a.val : Matrix (T ⊕ J) (T ⊕ J) ℝ) =
      orthogonalProductBlockMatrix (c' a) := by
    have h : j (E.symm a) = a.val := congrArg Subtype.val (E.apply_symm_apply a)
    exact h ▸ hblock (E.symm a)
  obtain ⟨q, hq, _⟩ :=
    exists_orthogonalProductSphericalMultiplicityEquiv_of_preimage (X := ℂ)
      A j.range e f hmem hdir c' hc' hbc' w hwker
  have he (k : K) : c' (j.rangeRestrict k) = c k :=
    congrArg c (E.symm_apply_apply k)
  refine ⟨c', q, hc', he, hbc', ?_⟩
  intro g n k hg hn
  apply hq g n
  have hk : j.rangeRestrict k = Subgroup.inclusion inf_le_left g := Subtype.ext hg
  rw [← hk, he, hn]

end Langlands.RealCoveringGroups
