import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviRootLengthRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SimpleRootHomComparison

/-! # The prescribed local comparison of the two linear simple factors -/

noncomputable section

open LieAlgebra LieModule IsKilling
open scoped Classical

namespace Langlands.RealCoveringGroups

/-- A Cartan map that scales corresponding roots and coroots has the
same multiplier on a root and its coroot. Evaluating on a second
coroot gives the scaled Cartan pairing.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem associatedCartan_scaled_pairing
    {I J V W V' W' : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup V'] [Module ℝ V'] [AddCommGroup W'] [Module ℝ W']
    (P : RootPairing I ℝ V W) (P' : RootPairing J ℝ V' W')
    (e : J → I) (D : W' →ₗ[ℝ] W) (k l : J → ℝ)
    (hcoroot : ∀ i, D (P'.coroot i) = k i • P.coroot (e i))
    (hroot : ∀ i x, P.toLinearMap (P.root (e i)) (D x) =
      l i * P'.toLinearMap (P'.root i) x) :
    (∀ i, l i = k i) ∧ ∀ i j, k i * P'.pairing i j = k j * P.pairing (e i) (e j) := by
  have heq (i j : J) : k j * P.pairing (e i) (e j) = l i * P'.pairing i j := by
    have h := hroot i (P'.coroot j)
    rw [hcoroot, map_smul, smul_eq_mul] at h
    exact h
  have hscale (i : J) : l i = k i := by
    have h := heq i i
    rw [P.pairing_same, P'.pairing_same] at h
    linarith
  exact ⟨hscale, fun i j ↦ (hscale i ▸ heq i j).symm⟩

/-- Restrict the scaled Cartan identities to a fixed component. The
factor logarithm coordinates enter only through the restriction
values on the simple coroots.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem associatedLevi_scaled_pairing_and_restriction
    {I J K S U W U' W' U_H W_H V' A_H : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup U'] [Module ℝ U'] [AddCommGroup W'] [Module ℝ W']
    [AddCommGroup U_H] [Module ℝ U_H] [AddCommGroup W_H] [Module ℝ W_H]
    [AddCommGroup V'] [Module ℝ V'] [AddCommGroup A_H] [Module ℝ A_H]
    (P : RootPairing I ℝ U W) (P' : RootPairing J ℝ U' W')
    (Q : RootPairing K ℝ U_H W_H)
    (e : J → I) (D : W' →ₗ[ℝ] W) (k l : J → ℝ)
    (hcoroot : ∀ i, D (P'.coroot i) = k i • P.coroot (e i))
    (hroot : ∀ i x, P.toLinearMap (P.root (e i)) (D x) =
      l i * P'.toLinearMap (P'.root i) x)
    (s : S → I) (s' : S → J) (v : S → K) (hs : ∀ i, e (s' i) = s i)
    (hpair : ∀ i j, Q.pairing (v i) (v j) = P'.pairing (s' i) (s' j))
    (c' : W' ≃ₗ[ℝ] V') (c_H : W_H ≃ₗ[ℝ] A_H) (d' : A_H →ₗ[ℝ] V')
    (hd' : ∀ i, d' (c_H (Q.coroot (v i))) = c' (P'.coroot (s' i))) :
    (∀ i j, k (s' i) * Q.pairing (v i) (v j) = k (s' j) * P.pairing (s i) (s j)) ∧
    ∀ i, D (c'.symm (d' (c_H (Q.coroot (v i))))) = k (s' i) • P.coroot (s i) := by
  have hp := (associatedCartan_scaled_pairing P P' e D k l hcoroot hroot).2
  constructor
  · intro i j
    simpa only [hpair, hs] using hp (s' i) (s' j)
  · intro i
    rw [hd', c'.symm_apply_apply, hcoroot, hs]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- Match the two linear simple factors by their simple coroots. The
ambient and factor parameter maps then commute with this matching.
In the split case the factor multipliers are one, and in the covered
case they are the multipliers of the intrinsic associated root datum.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_linearLeviFactor_lieEquiv_and_cartan_square
    {A A' V W V' W' Y L₁ L₂ : Type*}
    [Finite A] [Finite A'] [Nonempty A']
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup V'] [Module ℝ V'] [AddCommGroup W'] [Module ℝ W']
    [AddCommGroup Y] [Module ℝ Y]
    (P : RootPairing A ℝ V W) (Q : RootPairing A' ℝ V' W')
    [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    [Q.IsCrystallographic] [Q.IsReduced] [Q.IsIrreducible]
    (Δ : P.Base) (Δ' : Q.Base) (s : Δ'.support ↪ Δ.support)
    (hpair : ∀ i j : Δ'.support, Q.pairingIn ℤ i j = P.pairingIn ℤ (s i) (s j))
    (B : P.RootPositiveForm ℤ) (B' : Q.RootPositiveForm ℤ)
    [LieRing L₁] [LieAlgebra ℝ L₁] [FiniteDimensional ℝ L₁]
    [IsKilling ℝ L₁] [LieAlgebra.IsSimple ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂]
    [IsKilling ℝ L₂] [LieAlgebra.IsSimple ℝ L₂]
    {a₁ : LieSubalgebra ℝ L₁} [a₁.IsCartanSubalgebra] [IsTriangularizable ℝ a₁ L₁]
    {a₂ : LieSubalgebra ℝ L₂} [a₂.IsCartanSubalgebra] [IsTriangularizable ℝ a₂ L₂]
    (b₁ : (rootSystem a₁).Base) (b₂ : (rootSystem a₂).Base)
    (v₁ : Δ'.support ≃ b₁.support) (v₂ : Δ'.support ≃ b₂.support)
    (u₁ : W' →ₗ[ℝ] W) (u₂ : a₂ →ₗ[ℝ] Y)
    (D : Y →ₗ[ℝ] W) (D₁ : a₁ →ₗ[ℝ] W')
    (hu₁ : ∀ i : Δ'.support, u₁ (Q.coroot i) = P.coroot (s i)) :
    let covered := ∃ i : Δ'.support, P.IsG2 ∨ ∀ k, B.rootLength k ≤ B.rootLength (s i)
    let d (i : Δ.support) : ℝ :=
      if P.IsG2 ∨ ∀ k, B.rootLength k ≤ B.rootLength i then 2 else 1
    let d₁ (i : Δ'.support) : ℝ :=
      if covered ∧ (Q.IsG2 ∨ ∀ k, B'.rootLength k ≤ B'.rootLength i) then 2 else 1
    (∀ i j : Δ'.support, d (s i) * (rootSystem a₂).pairing (v₂ i) (v₂ j) =
      d (s j) * P.pairing (s i) (s j)) →
    (∀ i j : Δ'.support, d₁ i * (rootSystem a₁).pairing (v₁ i) (v₁ j) =
      d₁ j * Q.pairing i j) →
    (∀ i : Δ'.support, D (u₂ ((rootSystem a₂).coroot (v₂ i))) =
      d (s i) • P.coroot (s i)) →
    (∀ i : Δ'.support, D₁ ((rootSystem a₁).coroot (v₁ i)) = d₁ i • Q.coroot i) →
    ∃ (e : L₁ ≃ₗ⁅ℝ⁆ L₂) (hmap : a₁.map e.toLieHom = a₂),
      let c := e.ofSubalgebras a₁ a₂ hmap
      (∀ i : Δ'.support, c ((rootSystem a₁).coroot (v₁ i)) =
          (rootSystem a₂).coroot (v₂ i)) ∧
      D.comp u₂ = u₁.comp (D₁.comp c.symm.toLinearEquiv.toLinearMap) := by
  intro covered d d₁ h₂ h₁ hD hD₁
  have hscale (i : Δ'.support) : d (s i) = d₁ i := by
    by_cases hc : covered
    · have hi := Langlands.RootData.metaplectic_simpleRoot_iff_of_subdiagram
        P Q Δ Δ' s hpair B B' hc i
      exact if_congr (hi.symm.trans ⟨fun h ↦ ⟨hc, h⟩, And.right⟩) rfl rfl
    · have hn : ¬ (P.IsG2 ∨ ∀ k, B.rootLength k ≤ B.rootLength (s i)) := fun h ↦ hc ⟨i, h⟩
      change (if _ then (2 : ℝ) else 1) = (if _ then 2 else 1)
      rw [if_neg hn, if_neg (fun h ↦ hc h.1)]
  have hpair' (i j : Δ'.support) :
      (rootSystem a₁).pairing (v₁ i) (v₁ j) =
        (rootSystem a₂).pairing (v₂ i) (v₂ j) := by
    have hq : Q.pairing i j = P.pairing (s i) (s j) := by
      simpa only [RootPairing.algebraMap_pairingIn] using congrArg (algebraMap ℤ ℝ) (hpair i j)
    have hn : d₁ i ≠ 0 := by dsimp only [d₁]; split <;> norm_num
    apply mul_left_cancel₀ hn
    rw [h₁, hq, ← hscale i, ← hscale j, h₂]
  let v := v₁.symm.trans v₂
  let c := b₁.toCoweightBasis.equiv b₂.toCoweightBasis v
  have hc (i : b₁.support) : c ((rootSystem a₁).coroot i) = (rootSystem a₂).coroot (v i) := by
    rw [← b₁.toCoweightBasis_apply, ← b₂.toCoweightBasis_apply]
    exact Module.Basis.equiv_apply _ _ _ _
  have hv (i : Δ'.support) : v (v₁ i) = v₂ i := by simp [v]
  have hm (i j : b₁.support) :
      (rootSystem a₁).pairing i j = (rootSystem a₂).pairing (v i) (v j) := by
    obtain ⟨i, rfl⟩ := v₁.surjective i
    obtain ⟨j, rfl⟩ := v₁.surjective j
    simpa only [hv] using hpair' i j
  obtain ⟨e, hmap, he⟩ := exists_lieEquiv_extending_cartan_of_matched_simpleCoroots
    b₁ b₂ v hm c hc
  let f := e.ofSubalgebras a₁ a₂ hmap
  have hf (i : Δ'.support) : f ((rootSystem a₁).coroot (v₁ i)) =
      (rootSystem a₂).coroot (v₂ i) := by
    change f.toLinearEquiv ((rootSystem a₁).coroot (v₁ i)) = _
    rw [he, hc, hv]
  refine ⟨e, hmap, hf, ?_⟩
  apply b₂.toCoweightBasis.ext
  intro j
  obtain ⟨i, rfl⟩ := v₂.surjective j
  rw [b₂.toCoweightBasis_apply]
  change D (u₂ ((rootSystem a₂).coroot (v₂ i))) =
    u₁ (D₁ (f.symm ((rootSystem a₂).coroot (v₂ i))))
  rw [hD, ← hf, LieEquiv.symm_apply_apply, hD₁, map_smul, hu₁, hscale]

set_option backward.isDefEq.respectTransparency false in
/-- The Lie isomorphism of the reference and associated simple factors
gives the commuting Cartan square in the original logarithm coordinates.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_linearLeviFactor_lieEquiv_and_normalized_square
    {A A' V W V' W' Y L₁ L₂ X X' U U' Uref : Type*}
    [Finite A] [Finite A'] [Nonempty A']
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup V'] [Module ℝ V'] [AddCommGroup W'] [Module ℝ W']
    [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup X'] [Module ℝ X']
    [AddCommGroup U] [Module ℝ U] [AddCommGroup U'] [Module ℝ U']
    [AddCommGroup Uref] [Module ℝ Uref]
    (P : RootPairing A ℝ V W) (Q : RootPairing A' ℝ V' W')
    [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    [Q.IsCrystallographic] [Q.IsReduced] [Q.IsIrreducible]
    (Δ : P.Base) (Δ' : Q.Base) (s : Δ'.support ↪ Δ.support)
    (hpair : ∀ i j : Δ'.support, Q.pairingIn ℤ i j = P.pairingIn ℤ (s i) (s j))
    (B : P.RootPositiveForm ℤ) (B' : Q.RootPositiveForm ℤ)
    [LieRing L₁] [LieAlgebra ℝ L₁] [FiniteDimensional ℝ L₁]
    [IsKilling ℝ L₁] [LieAlgebra.IsSimple ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂]
    [IsKilling ℝ L₂] [LieAlgebra.IsSimple ℝ L₂]
    {a₁ : LieSubalgebra ℝ L₁} [a₁.IsCartanSubalgebra] [IsTriangularizable ℝ a₁ L₁]
    {a₂ : LieSubalgebra ℝ L₂} [a₂.IsCartanSubalgebra] [IsTriangularizable ℝ a₂ L₂]
    (b₁ : (rootSystem a₁).Base) (b₂ : (rootSystem a₂).Base)
    (v₁ : Δ'.support ≃ b₁.support) (v₂ : Δ'.support ≃ b₂.support)
    (u₁ : W' →ₗ[ℝ] W) (u₂ : a₂ →ₗ[ℝ] Y)
    (D : Y →ₗ[ℝ] W) (D₁ : a₁ →ₗ[ℝ] W')
    (c : W ≃ₗ[ℝ] X) (c' : Y ≃ₗ[ℝ] X')
    (c_H : W' ≃ₗ[ℝ] U) (c_H' : a₂ ≃ₗ[ℝ] U') (c_ref : a₁ ≃ₗ[ℝ] Uref)
    (hu₁ : ∀ i : Δ'.support, u₁ (Q.coroot i) = P.coroot (s i)) :
    let covered := ∃ i : Δ'.support, P.IsG2 ∨ ∀ k, B.rootLength k ≤ B.rootLength (s i)
    let d (i : Δ.support) : ℝ :=
      if P.IsG2 ∨ ∀ k, B.rootLength k ≤ B.rootLength i then 2 else 1
    let d₁ (i : Δ'.support) : ℝ :=
      if covered ∧ (Q.IsG2 ∨ ∀ k, B'.rootLength k ≤ B'.rootLength i) then 2 else 1
    (∀ i j : Δ'.support, d (s i) * (rootSystem a₂).pairing (v₂ i) (v₂ j) =
      d (s j) * P.pairing (s i) (s j)) →
    (∀ i j : Δ'.support, d₁ i * (rootSystem a₁).pairing (v₁ i) (v₁ j) =
      d₁ j * Q.pairing i j) →
    (∀ i : Δ'.support, D (u₂ ((rootSystem a₂).coroot (v₂ i))) =
      d (s i) • P.coroot (s i)) →
    (∀ i : Δ'.support, D₁ ((rootSystem a₁).coroot (v₁ i)) = d₁ i • Q.coroot i) →
    ∃ (e : L₁ ≃ₗ⁅ℝ⁆ L₂) (hmap : a₁.map e.toLieHom = a₂),
      let eA := e.ofSubalgebras a₁ a₂ hmap
      let D_norm := c.toLinearMap.comp (D.comp c'.symm.toLinearMap)
      let d_norm := c.toLinearMap.comp (u₁.comp c_H.symm.toLinearMap)
      let d'_norm := c'.toLinearMap.comp (u₂.comp c_H'.symm.toLinearMap)
      let D_ref := c_H.toLinearMap.comp (D₁.comp c_ref.symm.toLinearMap)
      let F_ref := c_H'.symm.trans (eA.symm.toLinearEquiv.trans c_ref)
      D_norm.comp d'_norm = d_norm.comp (D_ref.comp F_ref.toLinearMap) := by
  intro covered d d₁ h₂ h₁ hD hD₁
  obtain ⟨e, hmap, _, hcartan⟩ := exists_linearLeviFactor_lieEquiv_and_cartan_square
    P Q Δ Δ' s hpair B B' b₁ b₂ v₁ v₂ u₁ u₂ D D₁ hu₁ h₂ h₁ hD hD₁
  refine ⟨e, hmap, ?_⟩
  ext x
  change c (D (c'.symm (c' (u₂ (c_H'.symm x))))) =
    c (u₁ (c_H.symm (c_H (D₁ (c_ref.symm (c_ref
      ((e.ofSubalgebras a₁ a₂ hmap).symm (c_H'.symm x))))))))
  rw [c'.symm_apply_apply, c_H.symm_apply_apply, c_ref.symm_apply_apply]
  exact congrArg c (DFunLike.congr_fun hcartan (c_H'.symm x))

end Langlands.RealCoveringGroups
