import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticSchemePoints
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Matrix.DualNumber

/-! # Infinitesimal matrices of the symplectic scheme -/

noncomputable section

open AlgebraicGeometry CategoryTheory Matrix TrivSqZeroExt
open LieAlgebra
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.ClassicalAndExceptionalGroups

variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (r : ℕ)

local notation "ι" => Fin r ⊕ Fin r
local notation "M" B:arg => Matrix ι ι B
local notation "D" => DualNumber A
local notation "J" B:arg => Matrix.J (Fin r) B
local notation "T" => Matrix.dualNumberEquiv (R := A) (n := ι)
local notation "S" => Spec (CommRingCat.of R)
local notation "pt" B:arg => Scheme.asOver (Spec (CommRingCat.of B)) S
local notation "G" => Grp.X (symplecticGroupScheme R r)
local notation "sp" => LieAlgebra.Symplectic.sp (Fin r) A
local notation "aug" =>
  Scheme.Hom.asOver (Spec.map (CommRingCat.ofHom
    (AlgHom.toRingHom (TrivSqZeroExt.fstHom R A A)))) S

private theorem dualNumber_mem_symplecticGroup_iff (g : M D) (hg : (T g).fst = 1) :
    g ∈ symplecticGroup (Fin r) D ↔ (T g).snd ∈ sp := by
  let X := (T g).snd
  have he : T g = (⟨1, X⟩ : DualNumber (M A)) := TrivSqZeroExt.ext hg rfl
  have ht : T gᵀ = (⟨1, Xᵀ⟩ : DualNumber (M A)) := by
    apply TrivSqZeroExt.ext
    · change ((T g).fst)ᵀ = 1
      rw [hg, transpose_one]
    · rfl
  have hj : T (J D) = (⟨J A, 0⟩ : DualNumber (M A)) := by
    rw [← Matrix.map_J (Fin r) (TrivSqZeroExt.inlAlgHom A A A)]
    rfl
  rw [SymplecticGroup.mem_iff', ← (T).injective.eq_iff, map_mul, map_mul, ht, hj, he,
    Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  let y : DualNumber (M A) := ⟨1, Xᵀ⟩ * ⟨J A, 0⟩ * ⟨1, X⟩
  have hy₁ : y.fst = J A := by
    change ((1 : M A) * J A) * 1 = J A
    simp
  have hy₂ : y.snd = Xᵀ * J A + J A * X := by
    change ((1 : M A) * J A) * X + (1 * 0 + Xᵀ * J A) * 1 = _
    simp [add_comm]
  change y = (⟨J A, 0⟩ : DualNumber (M A)) ↔ Xᵀ * J A = J A * (-X)
  rw [Matrix.mul_neg, eq_neg_iff_add_eq_zero]
  constructor
  · intro h
    rw [← hy₂, h]
    rfl
  · intro h
    exact TrivSqZeroExt.ext hy₁ (hy₂.trans h)

private theorem augmentation_comp_eq_one_iff (p : pt D ⟶ G) :
    aug ≫ p = 1 ↔ (T (symplecticMatrixPointEquiv R D r p).val).fst = 1 := by
  let e := symplecticMatrixPointEquiv R A r
  have h : (e (aug ≫ p)).val =
      (T (symplecticMatrixPointEquiv R D r p).val).fst :=
    symplecticMatrixPointEquiv_precomp R D r (TrivSqZeroExt.fstHom R A A) p
  have h₁ : (e 1).val = 1 := by rw [map_one]; rfl
  rw [← h, ← h₁]
  exact ⟨fun hp ↦ congrArg (fun q ↦ (e q).val) hp, fun hp ↦ e.injective (Subtype.ext hp)⟩

/-- The points over dual numbers specializing to the identity correspond
to the infinitesimal symplectic matrices.

Blueprint: classical_and_exceptional_groups.symplectic_scheme_tangent_matrices
-/
def symplecticTangentMatrixEquiv :
    {p : pt D ⟶ G // aug ≫ p = 1} ≃ sp := by
  let e := symplecticMatrixPointEquiv R D r
  let f (p : {p : pt D ⟶ G // aug ≫ p = 1}) : sp :=
    ⟨(T (e p.val).val).snd, (dualNumber_mem_symplecticGroup_iff A r _
      ((augmentation_comp_eq_one_iff R A r _).mp p.property)).mp (e p.val).property⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro p q h
    apply Subtype.ext
    apply e.injective
    apply Subtype.ext
    apply (T).injective
    apply TrivSqZeroExt.ext
    · exact ((augmentation_comp_eq_one_iff R A r _).mp p.property).trans
        (((augmentation_comp_eq_one_iff R A r _).mp q.property).symm)
    · exact congrArg Subtype.val h
  · intro X
    let g := (T).symm (⟨1, X.val⟩ : DualNumber (M A))
    have hg : T g = (⟨1, X.val⟩ : DualNumber (M A)) := (T).apply_symm_apply _
    have hg₁ : (T g).fst = 1 := congrArg TrivSqZeroExt.fst hg
    have hg₂ : (T g).snd = X.val := congrArg TrivSqZeroExt.snd hg
    have hm : g ∈ symplecticGroup (Fin r) D :=
      (dualNumber_mem_symplecticGroup_iff A r g hg₁).mpr (by rw [hg₂]; exact X.property)
    let q : symplecticGroup (Fin r) D := ⟨g, hm⟩
    have hq : e (e.symm q) = q := e.apply_symm_apply q
    have hp : aug ≫ e.symm q = 1 := by
      apply (augmentation_comp_eq_one_iff R A r _).mpr
      change (T (e (e.symm q)).val).fst = 1
      rw [hq]
      exact hg₁
    refine ⟨⟨e.symm q, hp⟩, Subtype.ext ?_⟩
    change (T (e (e.symm q)).val).snd = X.val
    rw [hq]
    exact hg₂

/-- The tangent comparison takes the infinitesimal coefficient of each
entry of the matrix point.

Blueprint: classical_and_exceptional_groups.symplectic_scheme_tangent_matrices
-/
theorem symplecticTangentMatrixEquiv_apply
    (p : {p : pt D ⟶ G // aug ≫ p = 1}) :
    (symplecticTangentMatrixEquiv R A r p).val =
      (T (symplecticMatrixPointEquiv R D r p.val).val).snd := rfl

local notation "constantLift" =>
  Scheme.Hom.asOver (Spec.map (CommRingCat.ofHom
    (AlgHom.toRingHom (TrivSqZeroExt.inlAlgHom R A A)))) S

/-- Conjugation by a constant symplectic point acts on the infinitesimal
coefficient of a point over dual numbers by matrix conjugation.

Blueprint: classical_and_exceptional_groups.symplectic_scheme_tangent_matrices
-/
theorem symplecticDualNumberPoint_conj_snd (g : pt A ⟶ G) (p : pt D ⟶ G) :
    let e := symplecticMatrixPointEquiv R A r
    let eD := symplecticMatrixPointEquiv R D r
    (T (eD ((constantLift ≫ g) * p * (constantLift ≫ g⁻¹))).val).snd =
      (e g).val * (T (eD p).val).snd * (e g⁻¹).val := by
  let e := symplecticMatrixPointEquiv R A r
  let eD := symplecticMatrixPointEquiv R D r
  have hconst (x : pt A ⟶ G) :
      T (eD (constantLift ≫ x)).val = (⟨(e x).val, 0⟩ : DualNumber (M A)) := by
    have h := symplecticMatrixPointEquiv_precomp R A r (TrivSqZeroExt.inlAlgHom R A A) x
    change (eD (constantLift ≫ x)).val = (e x).val.map (TrivSqZeroExt.inlAlgHom R A A) at h
    rw [h]
    rfl
  have hm :
      (eD ((constantLift ≫ g) * p * (constantLift ≫ g⁻¹))).val =
        (eD (constantLift ≫ g)).val * (eD p).val * (eD (constantLift ≫ g⁻¹)).val := by
    simp only [map_mul]
    rfl
  change (T (eD ((constantLift ≫ g) * p * (constantLift ≫ g⁻¹))).val).snd =
    (e g).val * (T (eD p).val).snd * (e g⁻¹).val
  rw [hm, map_mul, map_mul, hconst, hconst]
  change ((e g).val * (T (eD p).val).fst) * 0 +
      ((e g).val * (T (eD p).val).snd + 0 * (T (eD p).val).fst) * (e g⁻¹).val =
    (e g).val * (T (eD p).val).snd * (e g⁻¹).val
  simp

end Langlands.ClassicalAndExceptionalGroups
