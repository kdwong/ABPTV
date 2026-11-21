import LanglandsLean.RepresentationTheory.RealCoveringGroups.ProductCartanCoroots
import LanglandsLean.AlgebraicGroups.RootData.LieEquivCartanRoots

/-! # The root decomposition under an actual product Lie equivalence -/

noncomputable section

open LieAlgebra LieModule Module RootPairing

namespace Langlands.RealCoveringGroups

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
