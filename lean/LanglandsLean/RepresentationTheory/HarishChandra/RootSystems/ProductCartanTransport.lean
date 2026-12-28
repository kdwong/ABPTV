import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ProductCartanRoots
import LanglandsLean.AlgebraicGroups.RootData.LieEquivCartanRoots

/-! # The root decomposition under an actual product Lie equivalence -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open LieAlgebra LieModule Module

variable {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
  [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
  [IsKilling ℝ L] [IsKilling ℝ M] [IsKilling ℝ (L × M)]
  (A : LieSubalgebra ℝ L) [A.IsCartanSubalgebra] [IsTriangularizable ℝ A L]
  (B : LieSubalgebra ℝ M) [B.IsCartanSubalgebra] [IsTriangularizable ℝ B M]

set_option quotPrecheck false in
local notation "S" => (A.comap (LieHom.fst ℝ L M) ⊓ B.comap (LieHom.snd ℝ L M) :
  LieSubalgebra ℝ (L × M))

variable [LieSubalgebra.IsCartanSubalgebra
  (A.comap (LieHom.fst ℝ L M) ⊓ B.comap (LieHom.snd ℝ L M))]
  [IsTriangularizable ℝ ↥(A.comap (LieHom.fst ℝ L M) ⊓ B.comap (LieHom.snd ℝ L M)) (L × M)]


omit [IsKilling ℝ M] [B.IsCartanSubalgebra] [IsTriangularizable ℝ B M] in
set_option backward.isDefEq.respectTransparency false in
private theorem productCartan_coroot_left (α : A.root) (β : (S).root)
    (he : ∀ h : S, β.1 h = α.1 ⟨h.val.1, h.property.1⟩) :
    ((IsKilling.coroot β.1 : S) : L × M) = (((IsKilling.coroot α.1 : A) : L), 0) := by
  have hα := A.isNonZero_coe_root α
  obtain ⟨T, E, F, ht, hE, hF⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
  have ht' : IsSl2Triple (T, (0 : M)) (E, 0) (F, 0) := by
    refine ⟨fun hz ↦ ht.h_ne_zero (congrArg Prod.fst hz), ?_, ?_, ?_⟩
    · exact Prod.ext (ht.lie_e_f) (zero_lie _)
    · exact Prod.ext (ht.lie_h_e_nsmul) (by simp)
    · exact Prod.ext (ht.lie_h_f_nsmul) (by simp)
  have hE' : (E, 0) ∈ rootSpace S (β.1 : S → ℝ) := by
    apply weightSpace_le_genWeightSpace
    apply (mem_weightSpace _ _).mpr
    intro h
    change ⁅h.val, (E, 0)⁆ = β.1 h • (E, 0)
    rw [he h]
    exact Prod.ext (IsKilling.lie_eq_smul_of_mem_rootSpace hE ⟨h.val.1, h.property.1⟩) (by simp)
  have hF' : (F, 0) ∈ rootSpace S (-(β.1 : S → ℝ)) := by
    apply weightSpace_le_genWeightSpace
    apply (mem_weightSpace _ _).mpr
    intro h
    change ⁅h.val, (F, 0)⁆ = (-β.1 h) • (F, 0)
    rw [he h]
    exact Prod.ext (IsKilling.lie_eq_smul_of_mem_rootSpace hF ⟨h.val.1, h.property.1⟩) (by simp)
  rw [← ht'.h_eq_coroot ((S).isNonZero_coe_root β) hE' hF',
    ht.h_eq_coroot hα hE hF]

omit [IsKilling ℝ L] [A.IsCartanSubalgebra] [IsTriangularizable ℝ A L] in
set_option backward.isDefEq.respectTransparency false in
private theorem productCartan_coroot_right (α : B.root) (β : (S).root)
    (he : ∀ h : S, β.1 h = α.1 ⟨h.val.2, h.property.2⟩) :
    ((IsKilling.coroot β.1 : S) : L × M) = (0, ((IsKilling.coroot α.1 : B) : M)) := by
  have hα := B.isNonZero_coe_root α
  obtain ⟨T, E, F, ht, hE, hF⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
  have ht' : IsSl2Triple ((0 : L), T) (0, E) (0, F) := by
    refine ⟨fun hz ↦ ht.h_ne_zero (congrArg Prod.snd hz), ?_, ?_, ?_⟩
    · exact Prod.ext (zero_lie _) (ht.lie_e_f)
    · exact Prod.ext (by simp) (ht.lie_h_e_nsmul)
    · exact Prod.ext (by simp) (ht.lie_h_f_nsmul)
  have hE' : (0, E) ∈ rootSpace S (β.1 : S → ℝ) := by
    apply weightSpace_le_genWeightSpace
    apply (mem_weightSpace _ _).mpr
    intro h
    change ⁅h.val, (0, E)⁆ = β.1 h • (0, E)
    rw [he h]
    exact Prod.ext (by simp) (IsKilling.lie_eq_smul_of_mem_rootSpace hE ⟨h.val.2, h.property.2⟩)
  have hF' : (0, F) ∈ rootSpace S (-(β.1 : S → ℝ)) := by
    apply weightSpace_le_genWeightSpace
    apply (mem_weightSpace _ _).mpr
    intro h
    change ⁅h.val, (0, F)⁆ = (-β.1 h) • (0, F)
    rw [he h]
    exact Prod.ext (by simp) (IsKilling.lie_eq_smul_of_mem_rootSpace hF ⟨h.val.2, h.property.2⟩)
  rw [← ht'.h_eq_coroot ((S).isNonZero_coe_root β) hE' hF',
    ht.h_eq_coroot hα hE hF]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- The Cartan and dual Cartan decompositions identify the product
roots and coroots with the respective factor vectors. Evaluation is
the sum of the factor evaluations.

Blueprint: unitary_shimura.product_cartan_roots
-/
theorem exists_productCartan_root_corootEquivalences :
    ∃ (e : A.root ⊕ B.root ≃ (S).root)
      (d : Dual ℝ S ≃ₗ[ℝ] Dual ℝ A × Dual ℝ B) (c : S ≃ₗ[ℝ] A × B),
      (∀ i, d ((IsKilling.rootSystem S).root (e (.inl i))) = ((IsKilling.rootSystem A).root i, 0)) ∧
      (∀ j, d ((IsKilling.rootSystem S).root (e (.inr j))) = (0, (IsKilling.rootSystem B).root j)) ∧
      (∀ i, c ((IsKilling.rootSystem S).coroot (e (.inl i))) = ((IsKilling.rootSystem A).coroot i, 0)) ∧
      (∀ j, c ((IsKilling.rootSystem S).coroot (e (.inr j))) = (0, (IsKilling.rootSystem B).coroot j)) ∧
      (∀ (f : Dual ℝ S) (h : S), f h = (d f).1 (c h).1 + (d f).2 (c h).2) ∧
      (∀ (i : A.root) (h : S), (e (.inl i)).1 h = i.1 ⟨h.val.1, h.property.1⟩) ∧
      (∀ (j : B.root) (h : S), (e (.inr j)).1 h = j.1 ⟨h.val.2, h.property.2⟩) := by
  obtain ⟨e, he₁, he₂⟩ := exists_productCartan_rootEquiv A B
  let c : S ≃ₗ[ℝ] A × B :=
    { toFun := fun h ↦ (⟨h.val.1, h.property.1⟩, ⟨h.val.2, h.property.2⟩)
      invFun := fun h ↦ ⟨(h.1.val, h.2.val), h.1.property, h.2.property⟩
      left_inv := fun h ↦ Subtype.ext (Prod.eta _)
      right_inv := fun h ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_add' := fun _ _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_smul' := fun _ _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  let lift : (Dual ℝ A × Dual ℝ B) ≃ₗ[ℝ] Dual ℝ S :=
    (Module.dualProdDualEquivDual ℝ A B).trans c.dualMap
  let d := lift.symm
  have hEval (f : Dual ℝ A × Dual ℝ B) (h : S) : lift f h = f.1 (c h).1 + f.2 (c h).2 := rfl
  refine ⟨e, d, c, ?_, ?_, ?_, ?_, ?_, he₁, he₂⟩
  · intro i
    apply lift.injective
    change lift (lift.symm ((IsKilling.rootSystem S).root (e (.inl i)))) = _
    rw [lift.apply_symm_apply]
    ext h
    rw [hEval]
    exact (he₁ i h).trans (add_zero _).symm
  · intro j
    apply lift.injective
    change lift (lift.symm ((IsKilling.rootSystem S).root (e (.inr j)))) = _
    rw [lift.apply_symm_apply]
    ext h
    rw [hEval]
    exact (he₂ j h).trans (zero_add _).symm
  · intro i
    have he := productCartan_coroot_left A B i (e (.inl i)) (he₁ i)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  · intro j
    have he := productCartan_coroot_right A B j (e (.inr j)) (he₂ j)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  · intro f h
    exact (LinearMap.congr_fun (lift.apply_symm_apply f) h).symm.trans (hEval (d f) h)

end

open LieAlgebra LieModule Module RootPairing

variable {L M D : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
  [LieRing D] [LieAlgebra ℝ D] [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
  [FiniteDimensional ℝ D] [IsKilling ℝ L] [IsKilling ℝ M] [IsKilling ℝ (L × M)]
  [IsKilling ℝ D]
  (A : LieSubalgebra ℝ L) [A.IsCartanSubalgebra] [IsTriangularizable ℝ A L]
  (B : LieSubalgebra ℝ M) [B.IsCartanSubalgebra] [IsTriangularizable ℝ B M]

set_option quotPrecheck false in
local notation "S" => (A.comap (LieHom.fst ℝ L M) ⊓ B.comap (LieHom.snd ℝ L M) :
  LieSubalgebra ℝ (L × M))

variable [LieSubalgebra.IsCartanSubalgebra
  (A.comap (LieHom.fst ℝ L M) ⊓ B.comap (LieHom.snd ℝ L M))]
  [IsTriangularizable ℝ ↥(A.comap (LieHom.fst ℝ L M) ⊓ B.comap (LieHom.snd ℝ L M)) (L × M)]
  (C : LieSubalgebra ℝ D) [C.IsCartanSubalgebra] [IsTriangularizable ℝ C D]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
/-- The product root and coroot coordinates transport through the given
Lie equivalence, retaining the root evaluations on the specified Cartan.

Blueprint: unitary_shimura.product_cartan_roots
-/
theorem exists_productCartan_root_corootEquivalences_of_lieEquiv
    (f : (L × M) ≃ₗ⁅ℝ⁆ D) (hf : (S).map f.toLieHom = C) :
    let g := f.ofSubalgebras S C hf
    let P := IsKilling.rootSystem C
    let P₁ := IsKilling.rootSystem A
    let P₂ := IsKilling.rootSystem B
    ∃ (e : A.root ⊕ B.root ≃ C.root)
      (d : Dual ℝ C ≃ₗ[ℝ] Dual ℝ A × Dual ℝ B) (c : C ≃ₗ[ℝ] A × B),
      (∀ i, d (P.root (e (.inl i))) = (P₁.root i, 0)) ∧
      (∀ j, d (P.root (e (.inr j))) = (0, P₂.root j)) ∧
      (∀ i, c (P.coroot (e (.inl i))) = (P₁.coroot i, 0)) ∧
      (∀ j, c (P.coroot (e (.inr j))) = (0, P₂.coroot j)) ∧
      (∀ x y, P.toLinearMap x y =
        P₁.toLinearMap (d x).1 (c y).1 + P₂.toLinearMap (d x).2 (c y).2) ∧
      (∀ (i : A.root) (y : S), (e (.inl i)).1 (g y) = i.1 ⟨y.val.1, y.property.1⟩) ∧
      (∀ (j : B.root) (y : S), (e (.inr j)).1 (g y) = j.1 ⟨y.val.2, y.property.2⟩) := by
  classical
  intro g P P₁ P₂
  let Q := IsKilling.rootSystem S
  obtain ⟨e₀, d₀, c₀, hr₁, hr₂, hc₁, hc₂, hp, he₁, he₂⟩ :=
    exists_productCartan_root_corootEquivalences A B
  obtain ⟨u, _, hspace, _⟩ := Langlands.RootData.exists_rootPairingEquiv_of_lieEquiv S C f hf
  let e := e₀.trans u.indexEquiv
  let w := RootPairing.Equiv.weightEquiv Q P u
  let z := RootPairing.Equiv.coweightEquiv Q P u
  let d := w.symm.trans d₀
  let c := z.trans c₀
  have hr (β : (S).root) : w.symm (P.root (u.indexEquiv β)) = Q.root β := by
    apply w.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (RootPairing.Hom.root_weightMap_apply Q P β u.toHom).symm
  have hc (β : (S).root) : z (P.coroot (u.indexEquiv β)) = Q.coroot β := by
    change u.coweightMap (P.coroot (u.indexEquiv β)) = Q.coroot β
    rw [RootPairing.Hom.coroot_coweightMap_apply Q P _ u.toHom, u.indexEquiv.symm_apply_apply]
  have he (β : (S).root) (y : S) : (u.indexEquiv β).1 (g y) = β.1 y := by
    obtain ⟨x, hx, hx₀⟩ := β.1.exists_ne_zero
    have hu := (hspace β x).mpr hx
    have hn : f x ≠ 0 := fun h ↦ hx₀ (f.injective (h.trans f.map_zero.symm))
    apply smul_left_injective ℝ hn
    have h₁ := IsKilling.lie_eq_smul_of_mem_rootSpace hu (g y)
    change ⁅f (y : L × M), f x⁆ = (u.indexEquiv β).1 (g y) • f x at h₁
    calc
      _ = ⁅f (y : L × M), f x⁆ := h₁.symm
      _ = f ⁅(y : L × M), x⁆ := (f.map_lie (y : L × M) x).symm
      _ = f (β.1 y • x) := congrArg f (IsKilling.lie_eq_smul_of_mem_rootSpace hx y)
      _ = _ := map_smul f (β.1 y) x
  refine ⟨e, d, c, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    change d₀ (w.symm (P.root (u.indexEquiv (e₀ (.inl i))))) = _
    rw [hr, hr₁]
  · intro j
    change d₀ (w.symm (P.root (u.indexEquiv (e₀ (.inr j))))) = _
    rw [hr, hr₂]
  · intro i
    change c₀ (z (P.coroot (u.indexEquiv (e₀ (.inl i))))) = _
    rw [hc, hc₁]
  · intro j
    change c₀ (z (P.coroot (u.indexEquiv (e₀ (.inr j))))) = _
    rw [hc, hc₂]
  · intro x y
    have h := LinearMap.congr_fun (RootPairing.Hom.weight_coweight_transpose_apply
      Q P y u.toHom) (w.symm x)
    change P.toLinearMap (w (w.symm x)) y =
      Q.toLinearMap (w.symm x) (z y) at h
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.trans (hp (w.symm x) (z y))
  · intro i y
    exact (he (e₀ (.inl i)) y).trans (he₁ i y)
  · intro j y
    exact (he (e₀ (.inr j)) y).trans (he₂ j y)

end Langlands.RealCoveringGroups
