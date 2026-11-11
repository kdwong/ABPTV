import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRootSigns

/-!
# The literal original positive-root Finsets in Cartan coordinates

The same original Cartan equivalence transports both the generalized
root spaces and the original finite sets of root functionals in the
original full Cartan coordinate spaces.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [LieRing M] [LieAlgebra ℝ M] [FiniteDimensional ℝ M]

set_option backward.isDefEq.respectTransparency false in
/-- The inverse image of the original target positive-root Lie image
is the original source positive-root Lie image for the same direction.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem positiveRootSpaceSum_comap_of_lieEquiv
    (e : L ≃ₗ⁅ℝ⁆ M) (a : LieSubalgebra ℝ L) (b : LieSubalgebra ℝ M)
    [a.IsCartanSubalgebra] [b.IsCartanSubalgebra]
    (hmap : a.map e.toLieHom = b) (H : a) :
    (b.toSubmodule ⊔ (⨆ β : {β : b.root // 0 < β.1 ((e.ofSubalgebras a b hmap) H)},
      (rootSpace b (β.1.1 : b → ℝ)).toSubmodule)).comap e.toLinearEquiv.toLinearMap =
    a.toSubmodule ⊔ (⨆ α : {α : a.root // 0 < α.1 H},
      (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) := by
  rw [← positiveRootSpaceSum_map_of_lieEquiv e a b hmap H,
    Submodule.comap_map_eq_of_injective e.toLinearEquiv.injective]

set_option backward.isDefEq.respectTransparency false in
open scoped Classical in
set_option maxHeartbeats 2000000 in
/-- The literal positive-root Finsets in the two original full Cartan
coordinate spaces are related by the actual coordinate pullback.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem positive_root_finset_eq_image_of_original_cartan_equivalence
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    (e : L ≃ₗ⁅ℝ⁆ M) (a : LieSubalgebra ℝ L) (b : LieSubalgebra ℝ M)
    [a.IsCartanSubalgebra] [b.IsCartanSubalgebra]
    (hmap : a.map e.toLieHom = b) (c₁ : a ≃ₗ[ℝ] V₁) (c₂ : b ≃ₗ[ℝ] V₂)
    (H₁ : a) (H₂ : b)
    (hsign : ∀ β : b.root,
      0 < β.1 ((e.ofSubalgebras a b hmap) H₁) ↔ 0 < β.1 H₂) :
    let roots₁ := (Finset.univ.filter (fun α : a.root ↦ 0 < α.1 H₁)).image
      (fun α ↦ (α.1 : a →ₗ[ℝ] ℝ).comp c₁.symm.toLinearMap)
    let roots₂ := (Finset.univ.filter (fun β : b.root ↦ 0 < β.1 H₂)).image
      (fun β ↦ (β.1 : b →ₗ[ℝ] ℝ).comp c₂.symm.toLinearMap)
    let q := c₂.symm.trans ((e.ofSubalgebras a b hmap).symm.toLinearEquiv.trans c₁)
    roots₂ = roots₁.image (fun α ↦ α.comp q.toLinearMap) := by
  classical
  dsimp only
  let f := e.ofSubalgebras a b hmap
  let q := c₂.symm.trans (f.symm.toLinearEquiv.trans c₁)
  obtain ⟨r, hr, _⟩ := exists_original_rootEquiv_of_cartan_map e a b hmap
  have hfunction (α : a.root) :
      ((r α).1 : b →ₗ[ℝ] ℝ).comp c₂.symm.toLinearMap =
        ((α.1 : a →ₗ[ℝ] ℝ).comp c₁.symm.toLinearMap).comp q.toLinearMap := by
    ext X
    change (r α).1 (c₂.symm X) = α.1 (c₁.symm (c₁ (f.symm (c₂.symm X))))
    rw [c₁.symm_apply_apply, ← hr α (f.symm (c₂.symm X)), f.apply_symm_apply]
  ext «λ»
  constructor
  · intro «hλ»
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp «hλ»
    let α := r.symm β
    have hα : 0 < α.1 H₁ := by
      have hp := (hsign β).mpr (Finset.mem_filter.mp hβ).2
      have heq := hr α H₁
      rw [r.apply_symm_apply] at heq
      exact heq ▸ hp
    apply Finset.mem_image.mpr
    refine ⟨(α.1 : a →ₗ[ℝ] ℝ).comp c₁.symm.toLinearMap, ?_, ?_⟩
    · exact Finset.mem_image.mpr
        ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ α, hα⟩, rfl⟩
    · have heq := hfunction α
      rw [r.apply_symm_apply] at heq
      exact heq.symm
  · intro «hλ»
    obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp «hλ»
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hμ
    have hp : 0 < (r α).1 H₂ := (hsign (r α)).mp (by
      rw [hr]
      exact (Finset.mem_filter.mp hα).2)
    exact Finset.mem_image.mpr ⟨r α,
      Finset.mem_filter.mpr ⟨Finset.mem_univ (r α), hp⟩, hfunction α⟩

end Langlands.RealCoveringGroups
