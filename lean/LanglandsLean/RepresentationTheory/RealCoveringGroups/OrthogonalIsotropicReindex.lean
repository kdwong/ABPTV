import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicCoordinates
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Reindexing orthogonal Lie algebras in paired coordinates

The home node is `unitary_shimura.orthogonal_isotropic_root_spaces`.
-/

noncomputable section

open Matrix Module
open LieAlgebra.Orthogonal

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {J L : Type*} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

private theorem reindex_so_mem_iff (e : J ≃ L) (X : Matrix J J ℂ) :
    Matrix.reindex e e X ∈ so L ℂ ↔ X ∈ so J ℂ := by
  rw [mem_so, mem_so]
  constructor
  · intro h
    ext i j
    simpa [Matrix.reindex, Matrix.submatrix] using congrArg (fun M : Matrix L L ℂ ↦ M (e i) (e j)) h
  · intro h
    ext i j
    simpa [Matrix.reindex, Matrix.submatrix] using
      congrArg (fun M : Matrix J J ℂ ↦ M (e.symm i) (e.symm j)) h

private theorem reindex_paired_mem_iff (e : J ≃ L) (opp : J → J)
    (ho : Function.Involutive opp) (X : Matrix J J ℂ) :
    Matrix.reindex e e X ∈ skewAdjointMatricesLieSubalgebra
      (orthogonalPairingMatrix (e ∘ opp ∘ e.symm)) ↔
      X ∈ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp) := by
  have ho' : Function.Involutive (e ∘ opp ∘ e.symm) := by
    intro x
    simp only [Function.comp_apply, Equiv.symm_apply_apply, ho _, Equiv.apply_symm_apply]
  rw [mem_orthogonalPairingLieAlgebra_iff _ ho', mem_orthogonalPairingLieAlgebra_iff _ ho]
  constructor
  · intro h i j
    simpa [Matrix.reindex, Matrix.submatrix] using h (e i) (e j)
  · intro h i j
    simpa [Matrix.reindex, Matrix.submatrix] using h (e.symm i) (e.symm j)

private def matrixLieReindex (e : J ≃ L)
    (P : LieSubalgebra ℂ (Matrix J J ℂ)) (Q : LieSubalgebra ℂ (Matrix L L ℂ))
    (h : ∀ X, Matrix.reindex e e X ∈ Q ↔ X ∈ P) : P ≃ₗ⁅ℂ⁆ Q := by
  let f := (Matrix.reindexAlgEquiv ℂ ℂ e).toLieEquiv
  have he : (P.map f.toLieHom : Set (Matrix L L ℂ)) = Q := by
    ext X
    constructor
    · rintro ⟨Y, hY, rfl⟩
      exact (h Y).mpr hY
    · intro hX
      refine ⟨f.symm X, (h _).mp ?_, f.apply_symm_apply X⟩
      change f (f.symm X) ∈ Q
      rwa [f.apply_symm_apply]
  exact (P.equivMapOfInjective f.toLieHom f.injective).trans (LieEquiv.ofEq _ _ he)

private theorem matrixLieReindex_apply (e : J ≃ L)
    (P : LieSubalgebra ℂ (Matrix J J ℂ)) (Q : LieSubalgebra ℂ (Matrix L L ℂ))
    (h : ∀ X, Matrix.reindex e e X ∈ Q ↔ X ∈ P) (X : P) :
    (matrixLieReindex e P Q h X : Matrix L L ℂ) = Matrix.reindex e e (X : Matrix J J ℂ) := rfl

/-- The complex orthogonal matrix Lie algebra and the Lie algebra of a
paired form are preserved by reindexing the coordinates. A comparison
between them transports with the same formula on the matrix entries.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem exists_orthogonalIsotropicLieEquiv_reindex (e : J ≃ L) (opp : J → J)
    (ho : Function.Involutive opp)
    (F : so J ℂ ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)) :
    let opp' := e ∘ opp ∘ e.symm
    ∃ F' : so L ℂ ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp'),
      ∀ X : so J ℂ,
        (F'.symm ⟨Matrix.reindex e e (F X : Matrix J J ℂ),
          (reindex_paired_mem_iff e opp ho _).mpr (F X).property⟩ : Matrix L L ℂ) =
            Matrix.reindex e e (X : Matrix J J ℂ) := by
  intro opp'
  let f := matrixLieReindex e (so J ℂ) (so L ℂ) (reindex_so_mem_iff e)
  let g := matrixLieReindex e (skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
    (skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp'))
    (reindex_paired_mem_iff e opp ho)
  refine ⟨f.symm.trans (F.trans g), fun X ↦ ?_⟩
  change (((f.symm.trans (F.trans g)).symm (g (F X))) : Matrix L L ℂ) = _
  rw [LieEquiv.symm_trans, LieEquiv.trans_apply, LieEquiv.symm_trans,
    LieEquiv.trans_apply, g.symm_apply_apply, F.symm_apply_apply, LieEquiv.symm_symm]
  rfl

omit [Fintype J] [Fintype L] in
private theorem reindex_single_complex (e : J ≃ L) (a b : J) :
    Matrix.reindex e e (Matrix.single a b (1 : ℂ)) = Matrix.single (e a) (e b) 1 := by
  simpa only [Matrix.reindex_apply, Equiv.symm_symm] using
    (Matrix.submatrix_single_equiv e.symm e.symm a b (1 : ℂ))

omit [Fintype J] [Fintype L] in
private theorem reindex_imaginary_skew (e : J ≃ L) (a b : J) :
    Matrix.reindex e e (Complex.I • (Matrix.single a b (1 : ℂ) - Matrix.single b a 1)) =
      Complex.I • (Matrix.single (e a) (e b) (1 : ℂ) - Matrix.single (e b) (e a) 1) := by
  have h : Matrix.reindex e e (Complex.I • (Matrix.single a b (1 : ℂ) - Matrix.single b a 1)) =
      Complex.I • (Matrix.reindex e e (Matrix.single a b (1 : ℂ)) -
        Matrix.reindex e e (Matrix.single b a (1 : ℂ))) := rfl
  rw [h, reindex_single_complex, reindex_single_complex]

/-- Reindexing the defining action sends the skew matrix of a plane to
the skew matrix of the corresponding plane in the new coordinates.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem orthogonalIsotropic_reindex_skew_apply (e : J ≃ L) (a b : J) (v : J → ℂ) :
    (Complex.I • (Matrix.single (e a) (e b) (1 : ℂ) - Matrix.single (e b) (e a) 1)).toLin'
      (v ∘ e.symm) =
      (((Complex.I • (Matrix.single a b (1 : ℂ) - Matrix.single b a 1)).toLin') v) ∘ e.symm := by
  rw [← reindex_imaginary_skew]
  simpa only [Matrix.toLin'_apply, Matrix.reindex_apply, Function.comp_def,
    Equiv.symm_symm, Equiv.symm_apply_apply] using
    (Matrix.submatrix_mulVec_equiv
      (Complex.I • (Matrix.single a b (1 : ℂ) - Matrix.single b a 1)) (v ∘ e.symm) e.symm e.symm)

/-- Transport the skew generators and the defining eigenbasis of a
paired orthogonal comparison to an equivalent coordinate set.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem exists_orthogonalPairedPlanes_reindex {κ : Type*} (e : J ≃ L)
    (opp : J → J) (ho : Function.Involutive opp) (p : κ ↪ J)
    (F : so J ℂ ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
    (hF : ∀ i, (F.symm (orthogonalPairingRootVector opp ho (p i) (p i)) : Matrix J J ℂ) =
      Complex.I • (Matrix.single (opp (p i)) (p i) 1 - Matrix.single (p i) (opp (p i)) 1))
    (b : Basis J ℂ (J → ℂ))
    (hb : ∀ i x, (x = p i ∨ x = opp (p i)) → ∃ a c : ℂ, c * c = -1 ∧
      b x = a • (Pi.basisFun ℂ J (p i) + c • Pi.basisFun ℂ J (opp (p i))))
    (hbD : ∀ i x,
      (F.symm (orthogonalPairingRootVector opp ho (p i) (p i)) : Matrix J J ℂ).toLin' (b x) =
        (((if x = p i then (1 : ℤ) else 0) - (if x = opp (p i) then 1 else 0) : ℤ) : ℂ) • b x) :
    let opp' := e ∘ opp ∘ e.symm
    let ho' : Function.Involutive opp' := fun x ↦ by
      simp only [opp', Function.comp_apply, Equiv.symm_apply_apply, ho _, Equiv.apply_symm_apply]
    let p' := p.trans e.toEmbedding
    ∃ (F' : so L ℂ ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp'))
      (b' : Basis L ℂ (L → ℂ)),
      (∀ i, (F'.symm (orthogonalPairingRootVector opp' ho' (p' i) (p' i)) : Matrix L L ℂ) =
        Complex.I • (Matrix.single (opp' (p' i)) (p' i) 1 - Matrix.single (p' i) (opp' (p' i)) 1)) ∧
      (∀ i x, (x = p' i ∨ x = opp' (p' i)) → ∃ a c : ℂ, c * c = -1 ∧
        b' x = a • (Pi.basisFun ℂ L (p' i) + c • Pi.basisFun ℂ L (opp' (p' i)))) ∧
      ∀ i x,
        (F'.symm (orthogonalPairingRootVector opp' ho' (p' i) (p' i)) : Matrix L L ℂ).toLin' (b' x) =
        (((if x = p' i then (1 : ℤ) else 0) - (if x = opp' (p' i) then 1 else 0) : ℤ) : ℂ) • b' x := by
  classical
  intro opp' ho' p'
  have hq (i : κ) : opp' (p' i) = e (opp (p i)) := by
    simp [opp', p']
  obtain ⟨F', hF'⟩ := exists_orthogonalIsotropicLieEquiv_reindex e opp ho F
  let r := LinearEquiv.funCongrLeft ℂ ℂ e.symm
  let b' := (b.reindex e).map r
  have hb' (x : L) : b' x = b (e.symm x) ∘ e.symm := by simp [b', r]; rfl
  have hstd (x : J) : Pi.basisFun ℂ J x ∘ e.symm = Pi.basisFun ℂ L (e x) := by
    ext y
    have he : e.symm y = x ↔ y = e x := e.symm_apply_eq
    simp [Pi.basisFun_apply, Pi.single_apply, he]
  let S := fun i ↦ orthogonalPairingRootVector opp ho (p i) (p i)
  let S' := fun i ↦ orthogonalPairingRootVector opp' ho' (p' i) (p' i)
  have hS (i : κ) : Matrix.reindex e e (S i : Matrix J J ℂ) = (S' i : Matrix L L ℂ) := by
    change Matrix.reindex e e (orthogonalPairingRootVector opp ho (p i) (p i) : Matrix J J ℂ) =
      (orthogonalPairingRootVector opp' ho' (p' i) (p' i) : Matrix L L ℂ)
    rw [orthogonalPairingRootVector_eq_diagonal, orthogonalPairingRootVector_eq_diagonal]
    ext a d
    by_cases he : a = d
    · subst d
      simp [Matrix.reindex_apply, opp', p', e.symm_apply_eq]
    · simp [Matrix.reindex_apply, Matrix.diagonal_apply_ne, he, e.symm.injective.ne he]
  have hcomp (i : κ) : (F'.symm (S' i) : Matrix L L ℂ) =
      Matrix.reindex e e (F.symm (S i) : Matrix J J ℂ) := by
    have he := hF' (F.symm (S i))
    have hY : F (F.symm (S i)) = S i := F.apply_symm_apply _
    have hr : ((⟨Matrix.reindex e e (F (F.symm (S i)) : Matrix J J ℂ),
        (reindex_paired_mem_iff e opp ho _).mpr (F (F.symm (S i))).property⟩ :
        skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp')) = S' i) :=
      Subtype.ext ((congrArg (fun U : skewAdjointMatricesLieSubalgebra
        (orthogonalPairingMatrix opp) ↦ Matrix.reindex e e (U : Matrix J J ℂ)) hY).trans (hS i))
    rwa [hr] at he
  have hskew (i : κ) : (F'.symm (S' i) : Matrix L L ℂ) =
      Complex.I • (Matrix.single (opp' (p' i)) (p' i) 1 - Matrix.single (p' i) (opp' (p' i)) 1) := by
    rw [hcomp, show (F.symm (S i) : Matrix J J ℂ) = _ from hF i, reindex_imaginary_skew, hq]
    rfl
  refine ⟨F', b', hskew, ?_, ?_⟩
  · intro i x hx
    have he : e.symm x = p i ∨ e.symm x = opp (p i) := by
      rcases hx with rfl | rfl
      · exact Or.inl (e.symm_apply_apply _)
      · rw [hq, e.symm_apply_apply]
        exact Or.inr rfl
    obtain ⟨a,c,hc,hv⟩ := hb i (e.symm x) he
    refine ⟨a,c,hc,?_⟩
    rw [hb', hv, hq]
    change r (a • (Pi.basisFun ℂ J (p i) + c • Pi.basisFun ℂ J (opp (p i)))) = _
    rw [map_smul, map_add, map_smul]
    change a • (Pi.basisFun ℂ J (p i) ∘ e.symm +
      c • (Pi.basisFun ℂ J (opp (p i)) ∘ e.symm)) = _
    rw [hstd, hstd]
    rfl
  · intro i x
    change (F'.symm (S' i) : Matrix L L ℂ).toLin' _ = _
    rw [hskew i, hb', hq, show p' i = e (p i) from rfl]
    have he := orthogonalIsotropic_reindex_skew_apply e (opp (p i)) (p i) (b (e.symm x))
    change _ = _ at he
    rw [he]
    have h := hbD i (e.symm x)
    rw [hF] at h
    rw [h]
    simp only [e.symm_apply_eq, Function.comp_def]
    rfl

end Langlands.RealCoveringGroups
