import LanglandsLean.AlgebraicGeometry.Comodule
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Bialgebra.Hom

noncomputable section

open Langlands.AlgebraicGeometry
open TensorProduct LinearMap Coalgebra Module
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

variable {A : Type u} {ι : Type v} [CommRing A] [Bialgebra ℝ A]

private theorem coproduct_contract_of_weight_le (β : Module.Basis ι ℝ A) (w : ι → ℕ)
    (φ : A →ₐc[ℝ] A) (hφ : ∀ i, φ (β i) = (2 : ℝ) ^ w i • β i)
    (hzero : ∀ i, w i = 0 → β i ∈ LinearMap.range (Algebra.linearMap ℝ A))
    (i j : ι) (hij : w i ≤ w j) :
    TensorProduct.rid ℝ A ((β.coord j).lTensor A (comul (β i))) = (β.coord j (β i)) • (1 : A) := by
  classical
  let f : A →ₗ[ℝ] A := φ
  have hcoord (k : ι) : β.coord k ∘ₗ f = (2 : ℝ) ^ w k • β.coord k := by
    apply β.ext
    intro l
    change β.coord k (φ (β l)) = (2 : ℝ) ^ w k • β.coord k (β l)
    by_cases h : k = l
    · subst l
      rw [hφ, map_smul]
    · simp [hφ, β.coord_apply, Basis.repr_self, h]
  let C := (TensorProduct.rid ℝ A).toLinearMap ∘ₗ (β.coord j).lTensor A
  have hC : C ∘ₗ TensorProduct.map f f = (2 : ℝ) ^ w j • (f ∘ₗ C) := by
    apply TensorProduct.ext'
    intro x y
    have hy := LinearMap.congr_fun (hcoord j) y
    change β.coord j (f y) = (2 : ℝ) ^ w j • β.coord j y at hy
    simp only [C, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe, TensorProduct.rid_tmul, LinearMap.smul_apply, hy, map_smul, smul_smul,
      smul_eq_mul]
  let y := C (comul (β i))
  have hy : (2 : ℝ) ^ w j • f y = (2 : ℝ) ^ w i • y := by
    calc
      _ = C (TensorProduct.map f f (comul (β i))) := (LinearMap.congr_fun hC _).symm
      _ = C (comul (φ (β i))) := congrArg C (CoalgHomClass.map_comp_comul_apply φ (β i))
      _ = _ := by rw [hφ, map_smul, map_smul]
  have hwt (k : ι) (hk : k ∈ (β.repr y).support) : w k = 0 := by
    have hcoeff := congrArg (β.coord k) hy
    have hf := LinearMap.congr_fun (hcoord k) y
    change β.coord k (f y) = (2 : ℝ) ^ w k • β.coord k y at hf
    rw [map_smul, map_smul, hf, smul_smul, ← pow_add] at hcoeff
    have hpow : (2 : ℝ) ^ (w j + w k) = (2 : ℝ) ^ w i := by
      apply mul_right_cancel₀ (b := β.coord k y)
      · exact Finsupp.mem_support_iff.mp hk
      · exact hcoeff
    have hn := (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hpow
    omega
  have hy₀ : y ∈ LinearMap.range (Algebra.linearMap ℝ A) := by
    rw [← β.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum]
    apply Submodule.sum_mem
    intro k hk
    exact Submodule.smul_mem _ _ (hzero k (hwt k hk))
  let ε : A →ₗ[ℝ] ℝ := counit
  have hε : ε ∘ₗ C = β.coord j ∘ₗ (TensorProduct.lid ℝ A).toLinearMap ∘ₗ ε.rTensor A := by
    apply TensorProduct.ext'
    intro x z
    simp [C, smul_eq_mul, mul_comm]
  have hyε : ε y = β.coord j (β i) := by
    have h := LinearMap.congr_fun hε (comul (β i))
    simpa [y, ε, Coalgebra.rTensor_counit_comul] using h
  obtain ⟨r, hr⟩ := hy₀
  have hr' : r • (1 : A) = y := by simpa [Algebra.smul_def] using hr
  have heq : r = β.coord j (β i) := by
    rw [← hyε, ← hr', map_smul]
    simp [ε]
  exact hr'.symm.trans (congrArg (· • (1 : A)) heq)

private theorem coaction_contract {V : Type u} [AddCommGroup V] [Module ℝ V]
    (ρ : Comodule ℝ A V) (ℓ : A →ₗ[ℝ] ℝ) (v : V) :
    ρ.coaction (TensorProduct.rid ℝ V (ℓ.lTensor V (ρ.coaction v))) =
      ((TensorProduct.rid ℝ A).toLinearMap ∘ₗ ℓ.lTensor A ∘ₗ comul).lTensor V (ρ.coaction v) := by
  let C (W : Type u) [AddCommGroup W] [Module ℝ W] :=
    (TensorProduct.rid ℝ W).toLinearMap ∘ₗ ℓ.lTensor W
  have hleft : C (V ⊗[ℝ] A) ∘ₗ ρ.coaction.rTensor A = ρ.coaction ∘ₗ C V := by
    apply TensorProduct.ext'
    intro x y
    simp [C]
  have hright : C (V ⊗[ℝ] A) ∘ₗ (TensorProduct.assoc ℝ V A A).symm.toLinearMap = (C A).lTensor V := by
    apply TensorProduct.ext_threefold'
    intro x y z
    simp [C, tmul_smul]
  have h := congrArg (C (V ⊗[ℝ] A)) (LinearMap.congr_fun ρ.coassoc v)
  change (C (V ⊗[ℝ] A) ∘ₗ ρ.coaction.rTensor A) (ρ.coaction v) =
    (C (V ⊗[ℝ] A) ∘ₗ (TensorProduct.assoc ℝ V A A).symm.toLinearMap) (comul.lTensor V (ρ.coaction v)) at h
  rw [hleft, hright] at h
  change (ρ.coaction ∘ₗ C V) (ρ.coaction v) = ((C A ∘ₗ comul).lTensor V) (ρ.coaction v)
  rw [LinearMap.lTensor_comp_apply]
  exact h

/-- If a real bialgebra has a basis of nonnegative weights for a bialgebra
endomorphism with eigenvalues `2 ^ n`, and its weight-zero basis vectors are
constants, then every nonzero finite-dimensional right comodule has a
nonzero fixed vector.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_fixed_of_homogeneousBasis (β : Module.Basis ι ℝ A) (w : ι → ℕ)
    (φ : A →ₐc[ℝ] A) (hφ : ∀ i, φ (β i) = (2 : ℝ) ^ w i • β i)
    (hzero : ∀ i, w i = 0 → β i ∈ LinearMap.range (Algebra.linearMap ℝ A))
    {V : Type u} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V] [Nontrivial V]
    (ρ : Comodule ℝ A V) : ∃ v : V, v ≠ 0 ∧ ρ.coaction v = v ⊗ₜ[ℝ] (1 : A) := by
  classical
  let b := Module.finBasis ℝ V
  let E := TensorProduct.equivFinsuppOfBasisRight (M := V) β
  let c k := E (ρ.coaction (b k))
  let S := Finset.univ.biUnion fun k ↦ (c k).support
  have hS : S.Nonempty := by
    obtain ⟨k⟩ : Nonempty (Fin (Module.finrank ℝ V)) :=
      Fin.pos_iff_nonempty.mp (Module.finrank_pos (R := ℝ) (M := V))
    have hc : c k ≠ 0 := by
      intro h
      have h' : ρ.coaction (b k) = 0 := E.injective (by simpa [c] using h)
      have hh := LinearMap.congr_fun ρ.counit (b k)
      exact b.ne_zero k (by simpa [h'] using hh.symm)
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hc
    exact ⟨i, Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hi⟩⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image S w hS
  obtain ⟨k, _, hkj⟩ := Finset.mem_biUnion.mp hj
  refine ⟨c k j, Finsupp.mem_support_iff.mp hkj, ?_⟩
  have h := coaction_contract ρ (β.coord j) (b k)
  rw [← TensorProduct.equivFinsuppOfBasisRight_apply] at h
  change ρ.coaction (c k j) = _ at h
  let L : A →ₗ[ℝ] A := (TensorProduct.rid ℝ A).toLinearMap ∘ₗ (β.coord j).lTensor A ∘ₗ comul
  have hL (i : ι) (hi : i ∈ (c k).support) : L (β i) = β.coord j (β i) • (1 : A) :=
    coproduct_contract_of_weight_le β w φ hφ hzero i j
      (hmax i (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hi⟩))
  change ρ.coaction (c k j) = L.lTensor V (ρ.coaction (b k)) at h
  rw [h, ← E.symm_apply_apply (ρ.coaction (b k))]
  change L.lTensor V (E.symm (c k)) = _
  rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum, map_sum]
  rw [Finset.sum_eq_single j]
  · simp [hL j hkj]
  · intro i hi hij
    simp [hL i hi, β.coord_apply, Basis.repr_self, hij]
  · exact fun h ↦ (h hkj).elim

end Langlands.RealCoveringGroups
