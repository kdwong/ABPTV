import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductSplitCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSplitNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDSplitNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerQuotients

/-! # The compact Cartan intersections in the split orthogonal products

The home node is `unitary_shimura.orthogonal_product_split_diagonal`.
-/

noncomputable section

open Matrix

namespace Langlands.RealCoveringGroups

variable {J T : Type*} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]

private theorem realSign_sq (d : ℤˣ) : (((d : ℤ) : ℝ)) ^ 2 = 1 := by
  rcases Int.units_eq_one_or d with h | h <;> norm_num [h]

private theorem shared_sign_columns_of_mem_splitCartan (e : J ↪ T)
    (g : (Matrix.specialOrthogonalGroup T ℝ : Type _) ×
      (Matrix.specialOrthogonalGroup J ℝ : Type _))
    (h : orthogonalProductBlockMatrix g ∈ orthogonalSplitCartanMatrices e) :
    ∃ d : J → ℤˣ,
      (∀ i j, g.1.val i (e j) = if i = e j then ((d j : ℤ) : ℝ) else 0) ∧
      (∀ i j, g.2.val i j = if i = j then ((d j : ℤ) : ℝ) else 0) := by
  classical
  obtain ⟨a, ha, hP, hQ⟩ := (orthogonalProductBlockMatrix_mem_splitCartanMatrices_iff e g).mp h
  let d (j : J) : ℤˣ := if a j = 1 then 1 else -1
  have hd (j : J) : ((d j : ℤ) : ℝ) = a j := by
    have hj : a j ^ 2 = (1 : ℝ) ^ 2 := by simpa using ha j
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hj with h | h <;> norm_num [d, h]
  refine ⟨d, ?_, ?_⟩
  · intro i j
    rw [hP, Matrix.diagonal_apply]
    by_cases hij : i = e j
    · subst i
      simp [e.injective.extend_apply, hd]
    · simp [hij]
  · intro i j
    rw [hQ, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij, hd]

/-- A compact pair in the paired Cartan lies in the compact split
normalizer.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem orthogonalProduct_mem_splitNormalizer_of_matrix_mem_splitCartan (e : J ↪ T)
    (g : (Matrix.specialOrthogonalGroup T ℝ : Type _) ×
      (Matrix.specialOrthogonalGroup J ℝ : Type _))
    (h : orthogonalProductBlockMatrix g ∈ orthogonalSplitCartanMatrices e) :
    g ∈ orthogonalProductSplitNormalizer e := by
  obtain ⟨d, hP, hQ⟩ := shared_sign_columns_of_mem_splitCartan e g h
  exact (orthogonalProduct_mem_splitNormalizer_iff e g).mpr ⟨1, d, d, hP, hQ⟩

/-- An element of the compact normalizer lying in the paired Cartan
acts trivially on the split directions.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem orthogonalProductSplitWeylAction_mem_ker_of_matrix_mem_splitCartan (e : J ↪ T)
    (g : orthogonalProductSplitNormalizer e)
    (h : orthogonalProductBlockMatrix g.val ∈ orthogonalSplitCartanMatrices e) :
    g ∈ (orthogonalProductSplitWeylAction e).ker :=
  (orthogonalProductSplitWeylAction_mem_ker_iff e g).mpr
    (shared_sign_columns_of_mem_splitCartan e g.val h)

omit [Fintype T] [DecidableEq T] in
/-- The type D signed kernel is the compact intersection with the
paired Cartan on two equal sets of coordinates.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem typeD_splitWeylAction_mem_ker_iff_cartan
    (g : orthogonalProductSplitNormalizer (Function.Embedding.refl J)) :
    g ∈ (typeD_splitWeylAction (J := J)).ker ↔
      orthogonalProductBlockMatrix g.val ∈ orthogonalSplitCartanMatrices (Function.Embedding.refl J) := by
  let e := Function.Embedding.refl J
  have he : g ∈ (typeD_splitWeylAction (J := J)).ker ↔
      g ∈ (orthogonalProductSplitWeylAction e).ker := by
    change typeD_splitWeylAction g = 1 ↔ orthogonalProductSplitWeylAction e g = 1
    exact Subtype.ext_iff
  rw [he]
  refine ⟨?_, orthogonalProductSplitWeylAction_mem_ker_of_matrix_mem_splitCartan e g⟩
  intro h
  obtain ⟨d, hP, hQ⟩ := (orthogonalProductSplitWeylAction_mem_ker_iff e g).mp h
  let a (j : J) := ((d j : ℤ) : ℝ)
  apply (orthogonalProductBlockMatrix_mem_splitCartanMatrices_iff e g.val).mpr
  refine ⟨a, fun j ↦ realSign_sq (d j), ?_, ?_⟩
  · ext i j
    have hij : g.val.1.val i j = if i = j then a j else 0 := hP i j
    rw [hij, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst i
      have hj : a j = Function.extend e a (fun _ ↦ 1) j :=
        (e.injective.extend_apply a (fun _ ↦ 1) j).symm
      simpa only [if_pos rfl, if_true] using hj
    · simp [h]
  · ext i j
    rw [hQ, Matrix.diagonal_apply]
    by_cases h : i = j <;> simp [a, h]

omit [Fintype T] [DecidableEq T] in
/-- In the odd orthogonal product the signed kernel is the compact
intersection with the paired Cartan, fixing the additional line.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem typeB_splitWeylAction_mem_ker_iff_cartan
    (g : orthogonalProductSplitNormalizer (Function.Embedding.inr : J ↪ Unit ⊕ J)) :
    g ∈ (orthogonalProductSplitWeylAction (Function.Embedding.inr : J ↪ Unit ⊕ J)).ker ↔
      orthogonalProductBlockMatrix g.val ∈
        orthogonalSplitCartanMatrices (Function.Embedding.inr : J ↪ Unit ⊕ J) := by
  let e : J ↪ Unit ⊕ J := Function.Embedding.inr
  refine ⟨?_, orthogonalProductSplitWeylAction_mem_ker_of_matrix_mem_splitCartan e g⟩
  intro h
  obtain ⟨d, _, hQ⟩ := (orthogonalProductSplitWeylAction_mem_ker_iff e g).mp h
  let a (j : J) := ((d j : ℤ) : ℝ)
  have hQdiag : g.val.2.val = Matrix.diagonal a := by
    ext i j
    rw [hQ, Matrix.diagonal_apply]
    by_cases h : i = j <;> simp [a, h]
  apply (orthogonalProductBlockMatrix_mem_splitCartanMatrices_iff e g.val).mpr
  refine ⟨a, fun j ↦ realSign_sq (d j), ?_, hQdiag⟩
  rw [typeB_splitWeylAction_kernel_block g h, hQdiag, ← Matrix.diagonal_one,
    Matrix.fromBlocks_diagonal]
  congr 1
  funext i
  cases i with
  | inl i =>
    symm
    apply Function.extend_apply'
    rintro ⟨j, hj⟩
    exact Sum.inr_ne_inl hj
  | inr j =>
    exact (e.injective.extend_apply a (fun _ ↦ 1) j).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
private theorem exists_orthogonalProductNormalizerProjection_of_mem_iff
    {G W : Type*} [Group G] [Group W] (A K : Subgroup G) (e : J ↪ T)
    (f : G →* (Matrix (T ⊕ J) (T ⊕ J) ℝ)ˣ)
    (c : K →* ((Matrix.specialOrthogonalGroup T ℝ : Type _) ×
      (Matrix.specialOrthogonalGroup J ℝ : Type _))) (hc : Function.Surjective c)
    (hblock : ∀ k : K, (f k.val : Matrix (T ⊕ J) (T ⊕ J) ℝ) = orthogonalProductBlockMatrix (c k))
    (hmem : ∀ x : G, x ∈ A ↔
      (f x : Matrix (T ⊕ J) (T ⊕ J) ℝ) ∈ orthogonalSplitCartanMatrices e)
    (hN : ∀ k : K, k.val ∈ Subgroup.normalizer (A : Set G) ↔
      c k ∈ orthogonalProductSplitNormalizer e)
    (w : orthogonalProductSplitNormalizer e →* W)
    (hwker : ∀ n, w n = 1 ↔ orthogonalProductBlockMatrix n.val ∈ orthogonalSplitCartanMatrices e) :
    let L := K ⊓ Subgroup.normalizer (A : Set G)
    ∃ p : L →* orthogonalProductSplitNormalizer e, Function.Surjective p ∧
      (∀ g, (p g).val = c (Subgroup.inclusion inf_le_left g)) ∧
      w.ker.comap p = A.subgroupOf L ∧ (A.subgroupOf L).map p = w.ker := by
  intro L
  let i : L →* K := Subgroup.inclusion inf_le_left
  let D := orthogonalProductSplitNormalizer e
  let p : L →* D := (c.comp i).codRestrict D fun g ↦ (hN (i g)).mp g.property.2
  have hp : Function.Surjective p := by
    intro n
    obtain ⟨k, hk⟩ := hc n.val
    have hn : k.val ∈ Subgroup.normalizer (A : Set G) := (hN k).mpr (hk.symm ▸ n.property)
    exact ⟨⟨k.val, k.property, hn⟩, Subtype.ext hk⟩
  have he : w.ker.comap p = A.subgroupOf L := by
    ext g
    change w (p g) = 1 ↔ g.val ∈ A
    have hb : (f g.val : Matrix (T ⊕ J) (T ⊕ J) ℝ) =
        orthogonalProductBlockMatrix (p g).val := hblock (i g)
    rw [hwker, ← hb, ← hmem]
  refine ⟨p, hp, fun _ ↦ rfl, he, ?_⟩
  rw [← he, Subgroup.map_comap_eq_self_of_surjective hp]

/-- The projection of the compact normalizer in a matrix realization maps
the compact Cartan intersection onto the kernel of the signed action.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem exists_orthogonalProductNormalizerProjection_of_matrix
    {G W : Type*} [Group G] [Group W] (A K : Subgroup G) (e : J ↪ T)
    (f : G →* (Matrix (T ⊕ J) (T ⊕ J) ℝ)ˣ)
    (hker : f.ker ≤ A)
    (hA : Set.range (fun a : A ↦ (f a.val : Matrix (T ⊕ J) (T ⊕ J) ℝ)) =
      orthogonalSplitCartanMatrices e)
    (c : K →* ((Matrix.specialOrthogonalGroup T ℝ : Type _) ×
      (Matrix.specialOrthogonalGroup J ℝ : Type _))) (hc : Function.Surjective c)
    (hblock : ∀ k : K, (f k.val : Matrix (T ⊕ J) (T ⊕ J) ℝ) = orthogonalProductBlockMatrix (c k))
    (w : orthogonalProductSplitNormalizer e →* W)
    (hwker : ∀ n, w n = 1 ↔ orthogonalProductBlockMatrix n.val ∈ orthogonalSplitCartanMatrices e) :
    let L := K ⊓ Subgroup.normalizer (A : Set G)
    ∃ p : L →* orthogonalProductSplitNormalizer e, Function.Surjective p ∧
      (∀ g, (p g).val = c (Subgroup.inclusion inf_le_left g)) ∧
      w.ker.comap p = A.subgroupOf L ∧ (A.subgroupOf L).map p = w.ker :=
  exists_orthogonalProductNormalizerProjection_of_mem_iff A K e f c hc hblock
    (mem_orthogonalSplitCartan_iff_matrix e A f hker hA)
    (fun k ↦ mem_normalizer_iff_orthogonalProduct_mem_splitNormalizer
      e A f hker hA k.val (c k) (hblock k)) w hwker

/-- The same projection is surjective when the split Cartan is the inverse
image of the paired Cartan matrices and realizes all upper-right directions.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem exists_orthogonalProductNormalizerProjection_of_preimage
    {G W : Type*} [Group G] [Group W] (A K : Subgroup G) (e : J ↪ T)
    (f : G →* (Matrix (T ⊕ J) (T ⊕ J) ℝ)ˣ)
    (hmem : ∀ x : G, x ∈ A ↔
      (f x : Matrix (T ⊕ J) (T ⊕ J) ℝ) ∈ orthogonalSplitCartanMatrices e)
    (hdir : ∀ t : J → ℝ, ∃ a : A,
      (f a.val : Matrix (T ⊕ J) (T ⊕ J) ℝ).toBlocks₁₂ = orthogonalProductSplitDiagonal e t)
    (c : K →* ((Matrix.specialOrthogonalGroup T ℝ : Type _) ×
      (Matrix.specialOrthogonalGroup J ℝ : Type _))) (hc : Function.Surjective c)
    (hblock : ∀ k : K, (f k.val : Matrix (T ⊕ J) (T ⊕ J) ℝ) = orthogonalProductBlockMatrix (c k))
    (w : orthogonalProductSplitNormalizer e →* W)
    (hwker : ∀ n, w n = 1 ↔ orthogonalProductBlockMatrix n.val ∈ orthogonalSplitCartanMatrices e) :
    let L := K ⊓ Subgroup.normalizer (A : Set G)
    ∃ p : L →* orthogonalProductSplitNormalizer e, Function.Surjective p ∧
      (∀ g, (p g).val = c (Subgroup.inclusion inf_le_left g)) ∧
      w.ker.comap p = A.subgroupOf L ∧ (A.subgroupOf L).map p = w.ker :=
  exists_orthogonalProductNormalizerProjection_of_mem_iff A K e f c hc hblock hmem
    (fun k ↦ mem_normalizer_iff_orthogonalProduct_mem_splitNormalizer_of_preimage
      e A f hmem hdir k.val (c k) (hblock k)) w hwker

set_option backward.isDefEq.respectTransparency false in
/-- The actual compact Weyl quotient is identified with the indicated
signed quotient of the split-direction stabilizer in a matrix realization.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem exists_orthogonalProductCompactWeylEquiv_of_matrix
    {G W : Type*} [Group G] [Group W] (A K : Subgroup G) (e : J ↪ T)
    (f : G →* (Matrix (T ⊕ J) (T ⊕ J) ℝ)ˣ)
    (hker : f.ker ≤ A)
    (hA : Set.range (fun a : A ↦ (f a.val : Matrix (T ⊕ J) (T ⊕ J) ℝ)) =
      orthogonalSplitCartanMatrices e)
    (c : K →* ((Matrix.specialOrthogonalGroup T ℝ : Type _) ×
      (Matrix.specialOrthogonalGroup J ℝ : Type _))) (hc : Function.Surjective c)
    (hblock : ∀ k : K, (f k.val : Matrix (T ⊕ J) (T ⊕ J) ℝ) = orthogonalProductBlockMatrix (c k))
    (w : orthogonalProductSplitNormalizer e →* W) (hw : Function.Surjective w)
    (hwker : ∀ n, w n = 1 ↔ orthogonalProductBlockMatrix n.val ∈ orthogonalSplitCartanMatrices e) :
    let L := K ⊓ Subgroup.normalizer (A : Set G)
    ∃ q : L ⧸ A.subgroupOf L ≃* W,
      ∀ (g : L) (n : orthogonalProductSplitNormalizer e),
        c (Subgroup.inclusion inf_le_left g) = n.val →
        q (QuotientGroup.mk g) = w n := by
  intro L
  obtain ⟨p, hp, hpc, he, _⟩ :=
    exists_orthogonalProductNormalizerProjection_of_matrix A K e f hker hA c hc hblock w hwker
  let F := w.comp p
  have hk : F.ker = A.subgroupOf L := he
  let q := (QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective F (hw.comp hp))
  refine ⟨q, fun g n hn ↦ ?_⟩
  simp only [q, MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  change w (p g) = w n
  exact congrArg w (Subtype.ext ((hpc g).trans hn))

end Langlands.RealCoveringGroups
