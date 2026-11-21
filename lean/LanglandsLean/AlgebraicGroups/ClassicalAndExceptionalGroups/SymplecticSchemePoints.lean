import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticBlockOpen

/-! # Matrix points of the symplectic group scheme -/

noncomputable section

open AlgebraicGeometry CategoryTheory Matrix WithConv
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.ClassicalAndExceptionalGroups

universe u

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (r : ℕ)

local notation "X" => Grp.X (symplecticGroupScheme R r)
local notation "J₀" => symplecticFormMatrix R r
local notation "pt" => Scheme.asOver (Spec (CommRingCat.of A)) (Spec (CommRingCat.of R))
local notation "M" => Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) A

private def symplecticPointEval (p : pt ⟶ X) :
    symplecticCoordinateAlgebra R r →ₐ[R] A :=
  (stabilizerQuotientPoints A J₀ p).ofConv

private theorem symplecticPointEval_matrix (p : pt ⟶ X) :
    (symplecticGenericBlockMatrix R r).map (symplecticPointEval R A r p) =
      Matrix.reindexAlgEquiv A A finSumFinEquiv.symm (bilinearStabilizerMatrixPointHom A J₀ p).val :=
  congrArg (Matrix.reindexAlgEquiv A A finSumFinEquiv.symm)
    (map_bilinearStabilizerGenericMatrix_point A J₀ p)

private def symplecticMatrixPointHom :
    (pt ⟶ X) →* Matrix.symplecticGroup (Fin r) A where
  toFun p := ⟨(symplecticGenericBlockMatrix R r).map (symplecticPointEval R A r p),
    SymplecticGroup.map_mem (symplecticGenericBlockMatrix_mem R r)
      (symplecticPointEval R A r p).toRingHom⟩
  map_one' := by
    apply Subtype.ext
    change (symplecticGenericBlockMatrix R r).map (symplecticPointEval R A r 1) = 1
    rw [symplecticPointEval_matrix, map_one, Units.val_one, map_one]
  map_mul' p q := by
    apply Subtype.ext
    change (symplecticGenericBlockMatrix R r).map (symplecticPointEval R A r (p * q)) =
      (symplecticGenericBlockMatrix R r).map (symplecticPointEval R A r p) *
        (symplecticGenericBlockMatrix R r).map (symplecticPointEval R A r q)
    rw [symplecticPointEval_matrix R A r (p * q), symplecticPointEval_matrix R A r p,
      symplecticPointEval_matrix R A r q, map_mul (bilinearStabilizerMatrixPointHom A J₀),
      Units.val_mul, map_mul]

/-- The points of the standard symplectic scheme are the matrices preserving its form.

Blueprint: classical_and_exceptional_groups.symplectic_scheme_points
-/
def symplecticMatrixPointEquiv :
    (pt ⟶ X) ≃* Matrix.symplecticGroup (Fin r) A :=
  MulEquiv.ofBijective (symplecticMatrixPointHom R A r) (by
    constructor
    · intro p q h
      apply (stabilizerQuotientPoints A J₀).injective
      apply WithConv.ofConv_injective
      apply symplecticCoordinate_ext R r
      exact congrArg Subtype.val h
    · intro g
      let f := symplecticEval R r (g : M) g.property
      let e := stabilizerQuotientPoints A J₀
      refine ⟨e.symm (toConv f), Subtype.ext ?_⟩
      change (symplecticGenericBlockMatrix R r).map (e (e.symm (toConv f))).ofConv = (g : M)
      rw [e.apply_symm_apply, toConv_ofConv]
      exact symplecticGenericBlockMatrix_map_eval R r (g : M) g.property)

theorem symplecticMatrixPointEquiv_apply_matrix (p : pt ⟶ X) :
    (symplecticMatrixPointEquiv R A r p).val =
      (symplecticGenericBlockMatrix R r).map (stabilizerQuotientPoints A J₀ p).ofConv :=
  rfl

/-- Extension of the value algebra maps the entries of the symplectic matrix.

Blueprint: classical_and_exceptional_groups.symplectic_scheme_points
-/
theorem symplecticMatrixPointEquiv_precomp
    {B : Type u} [CommRing B] [Algebra R B] (f : A →ₐ[R] B) (p : pt ⟶ X) :
    (symplecticMatrixPointEquiv R B r
      ((Spec.map (CommRingCat.ofHom f.toRingHom)).asOver (Spec (CommRingCat.of R)) ≫ p)).val =
      ((symplecticMatrixPointEquiv R A r p).val).map f := by
  let q := (Spec.map (CommRingCat.ofHom f.toRingHom)).asOver (Spec (CommRingCat.of R))
  have h := TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation_mapValue
    (symplecticCoordinateAlgebra R r) f rfl p
  have he : (stabilizerQuotientPoints B J₀ (q ≫ p)).ofConv =
      f.comp (stabilizerQuotientPoints A J₀ p).ofConv :=
    congrArg WithConv.ofConv h
  rw [symplecticMatrixPointEquiv_apply_matrix, symplecticMatrixPointEquiv_apply_matrix]
  change (symplecticGenericBlockMatrix R r).map (stabilizerQuotientPoints B J₀ (q ≫ p)).ofConv = _
  rw [he]
  rfl

/-- At a field-valued point, the image lies in the block open exactly when
the corresponding upper-left block is invertible.

Blueprint: classical_and_exceptional_groups.symplectic_scheme_points
-/
theorem symplecticMatrixPointEquiv_mem_blockOpen_iff
    (K : Type u) [Field K] [Algebra R K]
    (p : Scheme.asOver (Spec (CommRingCat.of K)) (Spec (CommRingCat.of R)) ⟶ X)
    (x : Spec (CommRingCat.of K)) :
    p.left x ∈ symplecticBlockOpen R r ↔
      IsUnit ((symplecticMatrixPointEquiv R K r p :
        Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K).toBlocks₁₁) := by
  let f := symplecticPointEval R K r p
  have hp : p.left =
      Spec.map (S := (CommRingCat.of K : CommRingCat.{u})) (CommRingCat.ofHom f.toRingHom) :=
    stabilizerQuotientPoints_left K J₀ p
  rw [hp]
  let prime : PrimeSpectrum K := x
  change f (symplecticUpperLeftDeterminant R r) ∉ prime.asIdeal ↔ _
  let : prime.asIdeal.IsPrime := prime.isPrime
  rw [prime.asIdeal.eq_bot_of_prime, Ideal.mem_bot, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hdet : f (symplecticUpperLeftDeterminant R r) =
      ((symplecticMatrixPointEquiv R K r p :
        Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K).toBlocks₁₁).det := by
    rw [symplecticUpperLeftDeterminant, AlgHom.map_det, AlgHom.mapMatrix_apply]
    rfl
  rw [hdet]

end Langlands.ClassicalAndExceptionalGroups
