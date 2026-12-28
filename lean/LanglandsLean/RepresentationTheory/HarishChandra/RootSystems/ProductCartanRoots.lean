import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.DerivedCartanRootComparison
import Mathlib.Algebra.Lie.Prod

/-! # The roots of the Cartan of a product -/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

private theorem exists_root_of_nonzero_product_weight
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (A : LieSubalgebra ℝ L) [A.IsCartanSubalgebra]
    (ψ : A → ℝ) (hψ : ψ ≠ 0) (x : L) (hx : x ≠ 0)
    (hm : x ∈ weightSpace L ψ) :
    ∃ i : A.root, ∀ h, i.1 h = ψ h := by
  have hn : genWeightSpace L ψ ≠ ⊥ := by
    intro hz
    have he := weightSpace_le_genWeightSpace (M := L) ψ hm
    exact hx (by simpa only [hz, LieSubmodule.mem_bot] using he)
  let α : Weight ℝ A L := ⟨ψ, hn⟩
  let i : A.root := ⟨α, by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change ψ ≠ 0
    exact hψ⟩
  exact ⟨i, fun _ ↦ rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- The adjoint roots of the product Cartan are exactly the factor
roots, extended by zero on the other summand.

Blueprint: unitary_shimura.product_cartan_roots
-/
theorem exists_productCartan_rootEquiv
    {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    (A : LieSubalgebra ℝ L) [A.IsCartanSubalgebra] [IsTriangularizable ℝ A L]
    (B : LieSubalgebra ℝ M) [B.IsCartanSubalgebra] [IsTriangularizable ℝ B M] :
    let S := A.comap (LieHom.fst ℝ L M) ⊓ B.comap (LieHom.snd ℝ L M)
    ∀ [S.IsCartanSubalgebra] [IsTriangularizable ℝ S (L × M)],
      ∃ e : A.root ⊕ B.root ≃ S.root,
        (∀ i h, (e (.inl i)).1 h = i.1 ⟨h.val.1, h.property.1⟩) ∧
        (∀ i h, (e (.inr i)).1 h = i.1 ⟨h.val.2, h.property.2⟩) := by
  classical
  intro S _ _
  let l (h : S) : A := ⟨h.val.1, h.property.1⟩
  let r (h : S) : B := ⟨h.val.2, h.property.2⟩
  let u (h : A) : S := ⟨(h.val, 0), h.property, B.zero_mem⟩
  let v (h : B) : S := ⟨(0, h.val), A.zero_mem, h.property⟩
  have hsplit (h : S) : u (l h) + v (r h) = h := by
    apply Subtype.ext
    exact Prod.ext (add_zero h.val.1) (zero_add h.val.2)
  have liftLeft (i : A.root) : ∃ j : S.root, ∀ h, j.1 h = i.1 (l h) := by
    obtain ⟨x, hx, ho⟩ := exists_forall_lie_eq_smul ℝ A L i.1
    let ψ : S → ℝ := fun h ↦ i.1 (l h)
    have hψ : ψ ≠ 0 := by
      intro he
      apply A.isNonZero_coe_root i
      funext h
      exact congrFun he (u h)
    have hx' : (x, (0 : M)) ≠ 0 := fun hz ↦ hx (congrArg Prod.fst hz)
    apply exists_root_of_nonzero_product_weight S ψ hψ (x, 0) hx'
    refine (mem_weightSpace ψ (x, 0)).mpr fun h ↦ Prod.ext (ho (l h)) ?_
    change ⁅h.val.2, (0 : M)⁆ = ψ h • (0 : M)
    rw [lie_zero, smul_zero]
  have liftRight (i : B.root) : ∃ j : S.root, ∀ h, j.1 h = i.1 (r h) := by
    obtain ⟨x, hx, ho⟩ := exists_forall_lie_eq_smul ℝ B M i.1
    let ψ : S → ℝ := fun h ↦ i.1 (r h)
    have hψ : ψ ≠ 0 := by
      intro he
      apply B.isNonZero_coe_root i
      funext h
      exact congrFun he (v h)
    have hx' : ((0 : L), x) ≠ 0 := fun hz ↦ hx (congrArg Prod.snd hz)
    apply exists_root_of_nonzero_product_weight S ψ hψ (0, x) hx'
    refine (mem_weightSpace ψ (0, x)).mpr fun h ↦ Prod.ext ?_ (ho (r h))
    change ⁅h.val.1, (0 : L)⁆ = ψ h • (0 : L)
    rw [lie_zero, smul_zero]
  let f₁ (i : A.root) : S.root := (liftLeft i).choose
  let f₂ (i : B.root) : S.root := (liftRight i).choose
  have hf₁ (i : A.root) (h : S) : (f₁ i).1 h = i.1 (l h) := (liftLeft i).choose_spec h
  have hf₂ (i : B.root) (h : S) : (f₂ i).1 h = i.1 (r h) := (liftRight i).choose_spec h
  have hdisj (i : A.root) (j : B.root) : f₁ i ≠ f₂ j := by
    intro hij
    apply A.isNonZero_coe_root i
    funext h
    have he := congrArg (fun k : S.root ↦ k.1 (u h)) hij
    rw [hf₁, hf₂] at he
    change i.1 h = (j.1 : B →ₗ[ℝ] ℝ) 0 at he
    exact he.trans (map_zero _)
  let f : A.root ⊕ B.root → S.root := Sum.elim f₁ f₂
  have hfi : Function.Injective f := by
    rintro (i | i) (j | j) h
    · apply congrArg Sum.inl
      apply Subtype.ext
      apply Weight.ext
      intro y
      have he := congrArg (fun k : S.root ↦ k.1 (u y)) h
      change (f₁ i).1 (u y) = (f₁ j).1 (u y) at he
      rw [hf₁, hf₁] at he
      exact he
    · exact (hdisj i j h).elim
    · exact (hdisj j i h.symm).elim
    · apply congrArg Sum.inr
      apply Subtype.ext
      apply Weight.ext
      intro y
      have he := congrArg (fun k : S.root ↦ k.1 (v y)) h
      change (f₂ i).1 (v y) = (f₂ j).1 (v y) at he
      rw [hf₂, hf₂] at he
      exact he
  have hfs : Function.Surjective f := by
    intro i
    obtain ⟨x, hx, ho⟩ := exists_forall_lie_eq_smul ℝ S (L × M) i.1
    by_cases hx₁ : x.1 = 0
    · have hx₂ : x.2 ≠ 0 := fun hz ↦ hx (Prod.ext hx₁ hz)
      let ψ : B → ℝ := fun h ↦ i.1 (v h)
      have hzero (y : A) : i.1 (u y) = 0 := by
        have he := congrArg Prod.snd (ho (u y))
        change ⁅(0 : M), x.2⁆ = i.1 (u y) • x.2 at he
        rw [zero_lie] at he
        exact (smul_eq_zero.mp he.symm).resolve_right hx₂
      have hfψ (h : S) : i.1 h = ψ (r h) := by
        calc
          i.1 h = i.1 (u (l h) + v (r h)) := congrArg (fun z : S ↦ i.1 z) (hsplit h).symm
          _ = ψ (r h) := by
            change (i.1 : S →ₗ[ℝ] ℝ) (u (l h) + v (r h)) = _
            rw [map_add]
            change i.1 (u (l h)) + ψ (r h) = ψ (r h)
            rw [hzero, zero_add]
      have hn : ψ ≠ 0 := by
        intro hz
        apply S.isNonZero_coe_root i
        funext h
        exact (hfψ h).trans (congrFun hz (r h))
      have hm : x.2 ∈ weightSpace M ψ :=
        (mem_weightSpace ψ x.2).mpr fun h ↦ congrArg Prod.snd (ho (v h))
      obtain ⟨j, hj⟩ := exists_root_of_nonzero_product_weight B ψ hn x.2 hx₂ hm
      refine ⟨.inr j, ?_⟩
      apply Subtype.ext
      apply Weight.ext
      intro h
      exact (hf₂ j h).trans ((hj (r h)).trans (hfψ h).symm)
    · let ψ : A → ℝ := fun h ↦ i.1 (u h)
      have hzero (y : B) : i.1 (v y) = 0 := by
        have he := congrArg Prod.fst (ho (v y))
        change ⁅(0 : L), x.1⁆ = i.1 (v y) • x.1 at he
        rw [zero_lie] at he
        exact (smul_eq_zero.mp he.symm).resolve_right hx₁
      have hfψ (h : S) : i.1 h = ψ (l h) := by
        calc
          i.1 h = i.1 (u (l h) + v (r h)) := congrArg (fun z : S ↦ i.1 z) (hsplit h).symm
          _ = ψ (l h) := by
            change (i.1 : S →ₗ[ℝ] ℝ) (u (l h) + v (r h)) = _
            rw [map_add]
            change ψ (l h) + i.1 (v (r h)) = ψ (l h)
            rw [hzero, add_zero]
      have hn : ψ ≠ 0 := by
        intro hz
        apply S.isNonZero_coe_root i
        funext h
        exact (hfψ h).trans (congrFun hz (l h))
      have hm : x.1 ∈ weightSpace L ψ :=
        (mem_weightSpace ψ x.1).mpr fun h ↦ congrArg Prod.fst (ho (u h))
      obtain ⟨j, hj⟩ := exists_root_of_nonzero_product_weight A ψ hn x.1 hx₁ hm
      refine ⟨.inl j, ?_⟩
      apply Subtype.ext
      apply Weight.ext
      intro h
      exact (hf₁ j h).trans ((hj (l h)).trans (hfψ h).symm)
  exact ⟨Equiv.ofBijective f ⟨hfi, hfs⟩, hf₁, hf₂⟩

end Langlands.RealCoveringGroups
