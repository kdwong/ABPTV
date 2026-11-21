import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteWeylRepresentations
import Mathlib.Data.Finset.Sum
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # A simple base for the disjoint product of two root systems -/

noncomputable section

open RootPairing

namespace Langlands.RealCoveringGroups

section Families

variable {ι ι₁ ι₂ X X₁ X₂ : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup X₁] [Module ℝ X₁]
  [AddCommGroup X₂] [Module ℝ X₂]

set_option backward.isDefEq.respectTransparency false in
private theorem productBaseFamily
    (e : ι₁ ⊕ ι₂ ≃ ι) (d : X ≃ₗ[ℝ] X₁ × X₂)
    (v : ι → X) (v₁ : ι₁ → X₁) (v₂ : ι₂ → X₂)
    (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (h₁ : ∀ i, d (v (e (.inl i))) = (v₁ i, 0))
    (h₂ : ∀ i, d (v (e (.inr i))) = (0, v₂ i))
    (hI₁ : LinearIndepOn ℝ v₁ s₁) (hI₂ : LinearIndepOn ℝ v₂ s₂)
    (hP₁ : ∀ i, v₁ i ∈ AddSubmonoid.closure (v₁ '' (s₁ : Set ι₁)) ∨
      -v₁ i ∈ AddSubmonoid.closure (v₁ '' (s₁ : Set ι₁)))
    (hP₂ : ∀ i, v₂ i ∈ AddSubmonoid.closure (v₂ '' (s₂ : Set ι₂)) ∨
      -v₂ i ∈ AddSubmonoid.closure (v₂ '' (s₂ : Set ι₂))) :
    let s := (s₁.disjSum s₂).map e.toEmbedding
    LinearIndepOn ℝ v s ∧ ∀ i, v i ∈ AddSubmonoid.closure (v '' (s : Set ι)) ∨
      -v i ∈ AddSubmonoid.closure (v '' (s : Set ι)) := by
  classical
  intro s
  have hmem₁ (i : ι₁) : e (.inl i) ∈ s ↔ i ∈ s₁ := by simp [s]
  have hmem₂ (i : ι₂) : e (.inr i) ∈ s ↔ i ∈ s₂ := by simp [s]
  let j : ↥s₁ ⊕ ↥s₂ → ↥s := Sum.elim
    (fun i ↦ ⟨e (.inl i.val), (hmem₁ _).mpr i.property⟩)
    (fun i ↦ ⟨e (.inr i.val), (hmem₂ _).mpr i.property⟩)
  have hj : Function.Bijective j := by
    constructor
    · rintro (i | i) (k | k) h
      · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (e.injective (congrArg Subtype.val h))))
      · exact (Sum.inl_ne_inr (e.injective (congrArg Subtype.val h))).elim
      · exact (Sum.inr_ne_inl (e.injective (congrArg Subtype.val h))).elim
      · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj (e.injective (congrArg Subtype.val h))))
    · rintro ⟨i, hi⟩
      obtain ⟨k, rfl⟩ := e.surjective i
      rcases k with k | k
      · exact ⟨.inl ⟨k, (hmem₁ k).mp hi⟩, rfl⟩
      · exact ⟨.inr ⟨k, (hmem₂ k).mp hi⟩, rfl⟩
  let J := Equiv.ofBijective j hj
  let l₁ := d.symm.toLinearMap.comp (LinearMap.inl ℝ X₁ X₂)
  let l₂ := d.symm.toLinearMap.comp (LinearMap.inr ℝ X₁ X₂)
  have hl₁ (i : ι₁) : l₁ (v₁ i) = v (e (.inl i)) := by
    apply d.injective
    exact (d.apply_symm_apply (v₁ i, 0)).trans (h₁ i).symm
  have hl₂ (i : ι₂) : l₂ (v₂ i) = v (e (.inr i)) := by
    apply d.injective
    exact (d.apply_symm_apply (0, v₂ i)).trans (h₂ i).symm
  constructor
  · change LinearIndependent ℝ (fun i : ↥s ↦ v i.val)
    apply (linearIndependent_equiv J).mp
    apply LinearIndependent.of_comp d.toLinearMap
    have he : d.toLinearMap ∘ ((fun i : ↥s ↦ v i.val) ∘ J) =
        Sum.elim (LinearMap.inl ℝ X₁ X₂ ∘ fun i : ↥s₁ ↦ v₁ i.val)
          (LinearMap.inr ℝ X₁ X₂ ∘ fun i : ↥s₂ ↦ v₂ i.val) := by
      funext i
      rcases i with i | i
      · exact h₁ i.val
      · exact h₂ i.val
    rw [he]
    exact linearIndependent_inl_union_inr' hI₁ hI₂
  · let U := AddSubmonoid.closure (v '' (s : Set ι))
    have hm₁ : AddSubmonoid.closure (v₁ '' (s₁ : Set ι₁)) ≤ U.comap l₁.toAddMonoidHom := by
      apply AddSubmonoid.closure_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      change l₁ (v₁ i) ∈ U
      rw [hl₁]
      exact AddSubmonoid.subset_closure ⟨e (.inl i), (hmem₁ i).mpr hi, rfl⟩
    have hm₂ : AddSubmonoid.closure (v₂ '' (s₂ : Set ι₂)) ≤ U.comap l₂.toAddMonoidHom := by
      apply AddSubmonoid.closure_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      change l₂ (v₂ i) ∈ U
      rw [hl₂]
      exact AddSubmonoid.subset_closure ⟨e (.inr i), (hmem₂ i).mpr hi, rfl⟩
    intro i
    obtain ⟨k, rfl⟩ := e.surjective i
    rcases k with k | k
    · rcases hP₁ k with h | h
      · exact Or.inl (by
          change v (e (.inl k)) ∈ U
          rw [← hl₁]
          exact hm₁ h)
      · exact Or.inr (by
          change -v (e (.inl k)) ∈ U
          rw [← hl₁, ← map_neg]
          exact hm₁ h)
    · rcases hP₂ k with h | h
      · exact Or.inl (by
          change v (e (.inr k)) ∈ U
          rw [← hl₂]
          exact hm₂ h)
      · exact Or.inr (by
          change -v (e (.inr k)) ∈ U
          rw [← hl₂, ← map_neg]
          exact hm₂ h)

end Families

variable {ι ι₁ ι₂ X Y X₁ Y₁ X₂ Y₂ : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup X₁] [Module ℝ X₁] [AddCommGroup Y₁] [Module ℝ Y₁]
  [AddCommGroup X₂] [Module ℝ X₂] [AddCommGroup Y₂] [Module ℝ Y₂]
  (P : RootPairing ι ℝ X Y) (P₁ : RootPairing ι₁ ℝ X₁ Y₁) (P₂ : RootPairing ι₂ ℝ X₂ Y₂)

set_option backward.isDefEq.respectTransparency false in
/-- The union of the two simple supports is a base for the root
system with both roots and coroots in the respective summands.

Blueprint: unitary_shimura.product_cartan_roots
-/
theorem exists_product_rootSystem_base (b₁ : P₁.Base) (b₂ : P₂.Base)
    (e : ι₁ ⊕ ι₂ ≃ ι) (d : X ≃ₗ[ℝ] X₁ × X₂) (c : Y ≃ₗ[ℝ] Y₁ × Y₂)
    (hr₁ : ∀ i, d (P.root (e (.inl i))) = (P₁.root i, 0))
    (hr₂ : ∀ j, d (P.root (e (.inr j))) = (0, P₂.root j))
    (hc₁ : ∀ i, c (P.coroot (e (.inl i))) = (P₁.coroot i, 0))
    (hc₂ : ∀ j, c (P.coroot (e (.inr j))) = (0, P₂.coroot j)) :
    ∃ b : P.Base, (∀ i, e (.inl i) ∈ b.support ↔ i ∈ b₁.support) ∧
      (∀ j, e (.inr j) ∈ b.support ↔ j ∈ b₂.support) := by
  obtain ⟨hI, hP⟩ := productBaseFamily e d P.root P₁.root P₂.root b₁.support b₂.support
    hr₁ hr₂ b₁.linearIndepOn_root b₂.linearIndepOn_root b₁.root_mem_or_neg_mem b₂.root_mem_or_neg_mem
  obtain ⟨hIc, hPc⟩ := productBaseFamily e c P.coroot P₁.coroot P₂.coroot b₁.support b₂.support
    hc₁ hc₂ b₁.linearIndepOn_coroot b₂.linearIndepOn_coroot b₁.coroot_mem_or_neg_mem b₂.coroot_mem_or_neg_mem
  let b : P.Base := ⟨(b₁.support.disjSum b₂.support).map e.toEmbedding, hI, hIc, hP, hPc⟩
  exact ⟨b, fun i ↦ by simp [b], fun j ↦ by simp [b]⟩

end Langlands.RealCoveringGroups
