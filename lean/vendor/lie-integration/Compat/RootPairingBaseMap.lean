/-
Copyright (c) 2025 Oliver Nash. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oliver Nash
-/
module

public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

/-!
Base transport from Mathlib commit 1b1ccf4b088b32fa3f23f2de1127433254a81e1e,
adapted to the explicit source and target arguments of Mathlib 4.33 equivalences.
The original base definition and root-pairing maps are unchanged.
-/

public section

noncomputable section
open Function Set Module

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)
  {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup N₂] [Module R N₂] {P₂ : RootPairing ι₂ R M₂ N₂}
  (e : P.Equiv P₂)

private lemma map_aux_pos [DecidableEq ι₂] (s : Finset ι) {f : ι → M} {f₂ : ι₂ → M₂}
    (e₁ : ι ≃ ι₂) (e₂ : M ≃ₗ[R] M₂) (he : f₂ ∘ e₁ = e₂ ∘ f) {i : ι₂}
    (hi : f (e₁.symm i) ∈ AddSubmonoid.closure (f '' s)) :
    f₂ i ∈ AddSubmonoid.closure (f₂ '' (s.image e₁)) := by
  have aux₁ : f (e₁.symm i) = e₂.symm (f₂ i) := by
    have h := congrFun he (e₁.symm i)
    simp_all
  have aux₂ : AddSubmonoid.closure (f₂ '' e₁ '' s) =
      (AddSubmonoid.closure (f '' s)).map e₂ := by
    rw [AddMonoidHom.map_mclosure, ← image_comp, ← image_comp, he]
  aesop

private lemma map_aux_neg [DecidableEq ι₂] (s : Finset ι) {f : ι → M} {f₂ : ι₂ → M₂}
    (e₁ : ι ≃ ι₂) (e₂ : M ≃ₗ[R] M₂) (he : f₂ ∘ e₁ = e₂ ∘ f) {i : ι₂}
    (hi : -f (e₁.symm i) ∈ AddSubmonoid.closure (f '' s)) :
    -f₂ i ∈ AddSubmonoid.closure (f₂ '' (s.image e₁)) := by
  have aux₁ : f (e₁.symm i) = e₂.symm (f₂ i) := by
    have h := congrFun he (e₁.symm i)
    simp_all
  have aux₂ : AddSubmonoid.closure (f₂ '' e₁ '' s) =
      (AddSubmonoid.closure (f '' s)).map e₂ := by
    rw [AddMonoidHom.map_mclosure, ← image_comp, ← image_comp, he]
  aesop

protected def map : P₂.Base where
  support := open scoped Classical in b.support.image e.indexEquiv
  linearIndepOn_root := by
    have aux : P₂.root ∘ e.indexEquiv =
        (RootPairing.Equiv.weightEquiv P P₂ e) ∘ P.root := e.root_weightMap.symm
    simp only [Finset.coe_image, ← linearIndepOn_equiv, aux]
    exact b.linearIndepOn_root.map_injOn _
      (RootPairing.Equiv.weightEquiv P P₂ e).injective.injOn
  linearIndepOn_coroot := by
    have aux : P₂.coroot ∘ e.indexEquiv =
        (RootPairing.Equiv.coweightEquiv P P₂ e).symm ∘ P.coroot := by
      funext i
      dsimp only [Function.comp_apply]
      apply (RootPairing.Equiv.coweightEquiv P P₂ e).injective
      rw [LinearEquiv.apply_symm_apply]
      exact (RootPairing.Hom.coroot_coweightMap_apply P P₂ (e.indexEquiv i) e.toHom).trans
        (congrArg P.coroot (e.indexEquiv.symm_apply_apply i))
    simp only [Finset.coe_image, ← linearIndepOn_equiv, aux]
    exact b.linearIndepOn_coroot.map_injOn _
      (RootPairing.Equiv.coweightEquiv P P₂ e).symm.injective.injOn
  root_mem_or_neg_mem i := by
    classical
    rcases b.root_mem_or_neg_mem (e.indexEquiv.symm i) with h | h
    · left
      exact map_aux_pos b.support e.indexEquiv (RootPairing.Equiv.weightEquiv P P₂ e)
        e.root_weightMap.symm h
    · right
      exact map_aux_neg b.support e.indexEquiv (RootPairing.Equiv.weightEquiv P P₂ e)
        e.root_weightMap.symm h
  coroot_mem_or_neg_mem i := by
    classical
    have aux : P₂.coroot ∘ e.indexEquiv =
        (RootPairing.Equiv.coweightEquiv P P₂ e).symm ∘ P.coroot := by
      funext j
      dsimp only [Function.comp_apply]
      apply (RootPairing.Equiv.coweightEquiv P P₂ e).injective
      rw [LinearEquiv.apply_symm_apply]
      exact (RootPairing.Hom.coroot_coweightMap_apply P P₂ (e.indexEquiv j) e.toHom).trans
        (congrArg P.coroot (e.indexEquiv.symm_apply_apply j))
    rcases b.coroot_mem_or_neg_mem (e.indexEquiv.symm i) with h | h
    · left
      exact map_aux_pos b.support e.indexEquiv
        (RootPairing.Equiv.coweightEquiv P P₂ e).symm aux h
    · right
      exact map_aux_neg b.support e.indexEquiv
        (RootPairing.Equiv.coweightEquiv P P₂ e).symm aux h

@[simp] lemma support_map_eq [DecidableEq ι₂] :
    (b.map e).support = b.support.image e.indexEquiv := by
  unfold Base.map
  convert rfl

def supportMapEquiv [DecidableEq ι₂] : b.support ≃ (b.map e).support where
  toFun i := ⟨e.indexEquiv i, by
    rw [support_map_eq]
    exact Finset.mem_image.mpr ⟨i, i.property, rfl⟩⟩
  invFun i := ⟨e.indexEquiv.symm i, by
    have hi : (i : ι₂) ∈ b.support.image e.indexEquiv := by
      simpa only [support_map_eq] using i.property
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hi
    simpa only [← hji, e.indexEquiv.symm_apply_apply] using hj⟩
  left_inv i := by
    apply Subtype.ext
    exact e.indexEquiv.symm_apply_apply i
  right_inv i := by
    apply Subtype.ext
    exact e.indexEquiv.apply_symm_apply i

@[simp] lemma supportMapEquiv_apply_coe [DecidableEq ι₂] (i : b.support) :
    ((b.supportMapEquiv e) i : ι₂) = e.indexEquiv i := (rfl)

@[simp] lemma supportMapEquiv_symm_apply_coe [DecidableEq ι₂] (i : (b.map e).support) :
    ((b.supportMapEquiv e).symm i : ι) = e.indexEquiv.symm i := (rfl)

lemma map_equiv_cartanMatrix [CharZero R] [P.IsCrystallographic] [P₂.IsCrystallographic]
    [DecidableEq ι₂] :
    (b.map e).cartanMatrix =
      b.cartanMatrix.reindex (b.supportMapEquiv e) (b.supportMapEquiv e) := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  apply FaithfulSMul.algebraMap_injective ℤ R
  simp only [cartanMatrix, cartanMatrixIn_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    supportMapEquiv_symm_apply_coe, RootPairing.algebraMap_pairingIn]
  have hpair (u v : ι) : P₂.pairing (e.indexEquiv u) (e.indexEquiv v) = P.pairing u v := by
    have h := congrArg (fun f : Module.Dual R M ↦ f (P.root u))
      (RootPairing.Hom.weight_coweight_transpose_apply P P₂ (P₂.coroot (e.indexEquiv v)) e.toHom)
    change P₂.toLinearMap (e.weightMap (P.root u)) (P₂.coroot (e.indexEquiv v)) =
      P.toLinearMap (P.root u) (e.coweightMap (P₂.coroot (e.indexEquiv v))) at h
    rw [RootPairing.Hom.root_weightMap_apply P P₂ u e.toHom,
      RootPairing.Hom.coroot_coweightMap_apply P P₂ (e.indexEquiv v) e.toHom,
      e.indexEquiv.symm_apply_apply] at h
    exact h
  simpa using hpair (e.indexEquiv.symm i) (e.indexEquiv.symm j)

end RootPairing.Base
