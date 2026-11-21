import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerMultiplicity
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Duality of the two normalizer multiplicity spaces

Home entry: `unitary_shimura.compact_multiplicity_weyl_action`.
For an irreducible subgroup type, composition of intertwining maps gives
the scalar pairing between the two multiplicity spaces by Schur's lemma.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

open Representation
open scoped MonoidAlgebra

variable {G F V : Type*} [Group G] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup V] [Module ℂ V] (H : Subgroup G) [H.Normal] [Finite H]
  (μ₀ : Representation ℂ G F) (τ : Representation ℂ G V)
  [FiniteDimensional ℂ F] [FiniteDimensional ℂ V] [IsIrreducible (μ₀.comp H.subtype)]

local notation "δH" => (μ₀.comp H.subtype : Representation ℂ H F)
local notation "τH" => (τ.comp H.subtype : Representation ℂ H V)
local notation "E" => NormalizerMultiplicity H μ₀ τ
local notation "D" => NormalizerMultiplicity H τ μ₀

private def schurScalar : (IntertwiningMap δH δH) ≃ₗ[ℂ] ℂ :=
  (LinearEquiv.ofBijective (Algebra.linearMap ℂ (IntertwiningMap δH δH))
    (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := δH))).symm

omit [H.Normal] [Finite H] in
private theorem schurScalar_one : schurScalar H μ₀ 1 = 1 := by
  have h := (schurScalar H μ₀).apply_symm_apply (1 : ℂ)
  change schurScalar H μ₀ (algebraMap ℂ (IntertwiningMap δH δH) 1) = 1 at h
  rwa [map_one] at h

private def compositionPairing : D →ₗ[ℂ] Module.Dual ℂ E :=
  let a := normalizerMultiplicityEquivHom H τ μ₀
  let b := normalizerMultiplicityEquivHom H μ₀ τ
  let q := IntertwiningMap.llcomp δH τH δH
  { toFun := fun f ↦ (schurScalar H μ₀).toLinearMap.comp ((q (a f)).comp b.toLinearMap)
    map_add' f g := by ext x; simp
    map_smul' c f := by ext x; simp }

omit [H.Normal] [FiniteDimensional ℂ V] in
private theorem pairing_injective : Function.Injective (compositionPairing H μ₀ τ) := by
  apply (injective_iff_map_eq_zero _).2
  intro f hf
  let a := normalizerMultiplicityEquivHom H τ μ₀ f
  by_contra hn
  have ha : a ≠ 0 := by
    intro h
    exact hn ((normalizerMultiplicityEquivHom H τ μ₀).injective (h.trans (map_zero _).symm))
  have hs := (IsIrreducible.surjective_or_eq_zero a).resolve_right ha
  let A := IntertwiningMap.equivLinearMapAsModule τH δH a
  let : Module.Projective ℂ[H] (Representation.asModule δH) := Module.projective_of_isSemisimpleRing _ _
  obtain ⟨b, hb⟩ := A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let g := (normalizerMultiplicityEquivHom H μ₀ τ).symm
    ((IntertwiningMap.equivLinearMapAsModule δH τH).symm b)
  have hzero := congrArg (fun l : Module.Dual ℂ E ↦ l g) hf
  have hc : a.comp (normalizerMultiplicityEquivHom H μ₀ τ g) = 1 := by
    ext v
    exact DFunLike.congr_fun hb v
  change schurScalar H μ₀ (a.comp (normalizerMultiplicityEquivHom H μ₀ τ g)) = 0 at hzero
  rw [hc, schurScalar_one] at hzero
  exact one_ne_zero hzero

omit [H.Normal] [FiniteDimensional ℂ V] in
private theorem pairing_flip_injective : Function.Injective (compositionPairing H μ₀ τ).flip := by
  apply (injective_iff_map_eq_zero _).2
  intro g hg
  let a := normalizerMultiplicityEquivHom H μ₀ τ g
  by_contra hn
  have ha : a ≠ 0 := by
    intro h
    exact hn ((normalizerMultiplicityEquivHom H μ₀ τ).injective (h.trans (map_zero _).symm))
  have hi := (IsIrreducible.injective_or_eq_zero a).resolve_right ha
  let A := IntertwiningMap.equivLinearMapAsModule δH τH a
  obtain ⟨b, hb⟩ := MonoidAlgebra.exists_leftInverse_of_injective A (LinearMap.ker_eq_bot.mpr hi)
  let f := (normalizerMultiplicityEquivHom H τ μ₀).symm
    ((IntertwiningMap.equivLinearMapAsModule τH δH).symm b)
  have hzero := congrArg (fun l : Module.Dual ℂ D ↦ l f) hg
  have hc : (normalizerMultiplicityEquivHom H τ μ₀ f).comp a = 1 := by
    ext v
    exact DFunLike.congr_fun hb v
  change schurScalar H μ₀ ((normalizerMultiplicityEquivHom H τ μ₀ f).comp a) = 0 at hzero
  rw [hc, schurScalar_one] at hzero
  exact one_ne_zero hzero

set_option backward.isDefEq.respectTransparency false in
/-- Composition, followed by Schur's scalar identification, identifies the
contravariant multiplicity representation with the dual of the covariant one.

Blueprint: unitary_shimura.compact_multiplicity_weyl_action
-/
def normalizerMultiplicityDualEquiv :
    (normalizerMultiplicityRepresentation H τ μ₀).Equiv
      (normalizerMultiplicityRepresentation H μ₀ τ).dual := by
  let P := compositionPairing H μ₀ τ
  have hi := pairing_injective H μ₀ τ
  have h₁ := LinearMap.finrank_le_finrank_of_injective hi
  have h₂ := LinearMap.finrank_le_finrank_of_injective (pairing_flip_injective H μ₀ τ)
  rw [Subspace.dual_finrank_eq] at h₂
  have hd : Module.finrank ℂ D = Module.finrank ℂ (Module.Dual ℂ E) := by
    rw [Subspace.dual_finrank_eq] at h₁ ⊢
    exact le_antisymm h₁ h₂
  refine Representation.Equiv.mk (LinearEquiv.ofBijective P
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩) ?_
  intro w
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  ext f g
  let a := normalizerMultiplicityEquivHom H τ μ₀ f
  let g' := normalizerMultiplicityRepresentation H μ₀ τ (QuotientGroup.mk n⁻¹) g
  let b := normalizerMultiplicityEquivHom H μ₀ τ g'
  change schurScalar H μ₀
    ((normalizerMultiplicityEquivHom H τ μ₀
      (normalizerMultiplicityRepresentation H τ μ₀ (QuotientGroup.mk n) f)).comp
      (normalizerMultiplicityEquivHom H μ₀ τ g)) = schurScalar H μ₀ (a.comp b)
  apply congrArg (schurScalar H μ₀)
  ext v
  have hcomm : a.comp b = schurScalar H μ₀ (a.comp b) • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact ((schurScalar H μ₀).symm_apply_apply _).symm
  have hv (x : F) := DFunLike.congr_fun hcomm x
  change ∀ x, a (b x) = schurScalar H μ₀ (a.comp b) • x at hv
  change μ₀ n (f.val (τ n⁻¹ (g.val v))) = a (b v)
  have hb : a (b (μ₀ n⁻¹ v)) = f.val (τ n⁻¹ (g.val v)) := by
    change f.val (τ n⁻¹ (g.val (μ₀ (n⁻¹)⁻¹ (μ₀ n⁻¹ v)))) = _
    simp
  rw [← hb, hv, hv, map_smul]
  simp

end Langlands.RealCoveringGroups
