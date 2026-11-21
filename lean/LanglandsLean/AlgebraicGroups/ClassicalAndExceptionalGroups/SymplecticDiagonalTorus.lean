import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticDiagonalCentralizer
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticSchemePoints
import LanglandsLean.AlgebraicGroups.Tori.DiagonalWeightEmbedding

/-! # The closed diagonal split torus of the symplectic group scheme -/

noncomputable section

open AlgebraicGeometry CategoryTheory Matrix Opposite WithConv
open Langlands.Tori TauCeti.GeneralLinear
open scoped Matrix BigOperators CategoryTheory.MonObj

namespace Langlands.ClassicalAndExceptionalGroups

universe u

variable (K : Type u) [Field K] (r : ℕ)

local notation "Lattice" => Fin r → ℤ
local notation "H" => AddMonoidAlgebra K Lattice
local notation "n" => Fin (r + r)

private def symplecticDiagonalGLWeight : n → Lattice :=
  symplecticDiagonalWeight r ∘ finSumFinEquiv.symm

private theorem symplecticDiagonalGLWeight_span :
    Submodule.span ℤ (Set.range (symplecticDiagonalGLWeight r)) = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun ℤ (Fin r)).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  refine ⟨finSumFinEquiv (Sum.inl i), ?_⟩
  rw [symplecticDiagonalGLWeight, Function.comp_apply, Equiv.symm_apply_apply, Pi.basisFun_apply]
  rfl

private def symplecticDiagonalGLBialgHom : coordinateHopfAlgebra K (r + r) →ₐc[K] H :=
  (exists_surjective_diagonalWeight_bialgHom (k := K) _
    (symplecticDiagonalGLWeight_span r)).choose

private theorem symplecticDiagonalGLBialgHom_surjective :
    Function.Surjective (symplecticDiagonalGLBialgHom K r) :=
  (exists_surjective_diagonalWeight_bialgHom (k := K) _
    (symplecticDiagonalGLWeight_span r)).choose_spec.1

private theorem symplecticDiagonalGLBialgHom_generic :
    toSymplecticBlocks r H ((genericMatrix K (r + r)).map
      (symplecticDiagonalGLBialgHom K r).toAlgHom) = symplecticUniversalDiagonal K r := by
  let φ := symplecticDiagonalGLBialgHom K r
  have h := (exists_surjective_diagonalWeight_bialgHom (k := K) _
    (symplecticDiagonalGLWeight_span r)).choose_spec.2 H (AlgHom.id K H)
  change (pointsMulEquiv (r + r) (toConv ((AlgHom.id K H).comp φ.toAlgHom))).val =
    diagonal (fun i ↦ (AlgHom.id K H)
      (AddMonoidAlgebra.single (symplecticDiagonalGLWeight r i) 1)) at h
  simp only [AlgHom.id_comp, AlgHom.id_apply] at h
  have hX : (genericMatrix K (r + r)).map φ.toAlgHom =
      diagonal (fun i ↦ AddMonoidAlgebra.single (symplecticDiagonalGLWeight r i) 1) := by
    simpa only [← pointsMulEquiv_apply, h] using
      map_genericMatrix_eq_coe_pointToGeneralLinear (r + r) φ.toAlgHom
  change toSymplecticBlocks r H ((genericMatrix K (r + r)).map φ.toAlgHom) = _
  rw [hX]
  change (diagonal (fun i ↦ AddMonoidAlgebra.single (symplecticDiagonalGLWeight r i) (1 : K))).submatrix
    finSumFinEquiv finSumFinEquiv = _
  rw [Matrix.submatrix_diagonal_equiv]
  simp [symplecticDiagonalGLWeight, symplecticUniversalDiagonal, Function.comp_def]

private theorem symplecticDiagonalGLBialgHom_preserves :
    let Y := (genericMatrix K (r + r)).map (symplecticDiagonalGLBialgHom K r).toAlgHom
    let J' := (symplecticFormMatrix K r).map (algebraMap K H)
    Y * J' * Yᵀ = J' := by
  dsimp only
  apply (toSymplecticBlocks_mem_iff K r _).mp
  rw [symplecticDiagonalGLBialgHom_generic]
  exact symplecticUniversalDiagonal_mem K r

/-- The coordinate Hopf algebra of the diagonal split torus. -/
abbrev symplecticDiagonalTorusAlgebra : CommHopfAlgCat.{u} K := CommHopfAlgCat.of K H

/-- The split torus whose lattice has the standard coordinate characters. -/
abbrev symplecticDiagonalTorus : Grp (Over (Spec (CommRingCat.of K))) :=
  (hopfSpec (CommRingCat.of K)).obj (op (symplecticDiagonalTorusAlgebra K r))

theorem symplecticDiagonalTorus_isSplit : IsSplitTorus K (symplecticDiagonalTorus K r) := by
  let L := ULift.{u} Lattice
  let e : L ≃ₗ[ℤ] Lattice := ULift.moduleEquiv
  let : Module.Free ℤ L := Module.Free.of_equiv e.symm
  let f := CommHopfAlgCat.isoMk (AddMonoidAlgebra.domCongrBialgEquiv K K e.toAddEquiv)
  exact IsSplitTorus.of_iso K
    (((hopfSpec (CommRingCat.of K)).mapIso f.op).trans
      (diagonalSpectrumIso (K := K) (L := L)).symm)
    (isSplitTorus_splitTorus K (FGModuleCat.of ℤ L))

/-- Restriction of symplectic matrix coordinates to the diagonal torus. -/
def symplecticDiagonalTorusCoordinates :
    symplecticCoordinateAlgebra K r ⟶ symplecticDiagonalTorusAlgebra K r :=
  bilinearStabilizerLift (symplecticFormMatrix K r)
    (CommHopfAlgCat.ofHom (symplecticDiagonalGLBialgHom K r))
    (symplecticDiagonalGLBialgHom_preserves K r)

/-- The closed diagonal torus of the symplectic group scheme.

Blueprint: classical_and_exceptional_groups.symplectic_diagonal_torus
-/
def symplecticDiagonalTorusInclusion :
    symplecticDiagonalTorus K r ⟶ symplecticGroupScheme K r :=
  (hopfSpec (CommRingCat.of K)).map (symplecticDiagonalTorusCoordinates K r).op

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 300000 in
theorem symplecticDiagonalTorusInclusion_isClosedImmersion :
    IsClosedImmersion (symplecticDiagonalTorusInclusion K r).hom.hom.left := by
  unfold symplecticDiagonalTorusInclusion
  apply (TauCeti.CommHopfAlgCat.isClosedImmersion_hopfSpec_map_iff
    (S := CommRingCat.of K) (A := symplecticCoordinateAlgebra K r)
    (B := symplecticDiagonalTorusAlgebra K r) (symplecticDiagonalTorusCoordinates K r)).mpr
  unfold symplecticDiagonalTorusCoordinates
  exact bilinearStabilizerLift_surjective (D := symplecticDiagonalTorusAlgebra K r)
    (symplecticFormMatrix K r)
    (CommHopfAlgCat.ofHom (symplecticDiagonalGLBialgHom K r))
    (symplecticDiagonalGLBialgHom_preserves K r)
    (symplecticDiagonalGLBialgHom_surjective K r)


theorem symplecticDiagonalTorus_generic :
    (symplecticGenericBlockMatrix K r).map (symplecticDiagonalTorusCoordinates K r).hom.toAlgHom =
      symplecticUniversalDiagonal K r := by
  let f : coordinateHopfAlgebra K (r + r) ⟶ symplecticDiagonalTorusAlgebra K r :=
    CommHopfAlgCat.ofHom (symplecticDiagonalGLBialgHom K r)
  have h := map_bilinearStabilizerGenericMatrix_lift (symplecticFormMatrix K r) f
    (symplecticDiagonalGLBialgHom_preserves K r)
  calc
    _ = toSymplecticBlocks r H ((genericMatrix K (r + r)).map f.hom.toAlgHom) :=
      congrArg (toSymplecticBlocks r H) h
    _ = _ := symplecticDiagonalGLBialgHom_generic K r

/-- The point map of the closed torus evaluates the universal diagonal matrix.

Blueprint: classical_and_exceptional_groups.symplectic_diagonal_torus
-/
theorem symplecticDiagonalTorusInclusion_point_matrix
    (A : Type u) [CommRing A] [Algebra K A] (e : H →ₐ[K] A) :
    let p := AlgebraicGeometry.Spec.mapMulEquiv (toConv e)
    (symplecticMatrixPointEquiv K A r
      (p ≫ (symplecticDiagonalTorusInclusion K r).hom.hom)).val =
      (symplecticUniversalDiagonal K r).map e := by
  dsimp only
  let p := AlgebraicGeometry.Spec.mapMulEquiv (toConv e)
  let φ := (symplecticDiagonalTorusCoordinates K r).hom
  let j := symplecticDiagonalTorusInclusion K r
  have hp : p ≫ j.hom.hom = AlgebraicGeometry.Spec.mapMulEquiv (toConv (e.comp φ.toAlgHom)) := by
    symm
    exact TauCeti.CommHopfAlgCat.mapMulEquiv_mapDomain (CommAlgCat.of K A) φ (toConv e)
  have hEval :
      (stabilizerQuotientPoints A (symplecticFormMatrix K r) (p ≫ j.hom.hom)).ofConv =
        e.comp φ.toAlgHom := by
    rw [hp]
    exact congrArg WithConv.ofConv
      ((stabilizerQuotientPoints A (symplecticFormMatrix K r)).apply_symm_apply
        (toConv (e.comp φ.toAlgHom)))
  change (symplecticMatrixPointEquiv K A r (p ≫ j.hom.hom)).val = _
  rw [symplecticMatrixPointEquiv_apply_matrix, hEval]
  change ((symplecticGenericBlockMatrix K r).map
    (symplecticDiagonalTorusCoordinates K r).hom.toAlgHom).map e = _
  rw [symplecticDiagonalTorus_generic]

private def symplecticDiagonalTorusEval (A : Type u) [CommRing A] [Algebra K A]
    (d : Fin r → Aˣ) : H →ₐ[K] A :=
  AddMonoidAlgebra.lift K A Lattice
    { toFun := fun w ↦ (∏ i, d i ^ w.toAdd i : Aˣ).val
      map_one' := by simp
      map_mul' w v := by
        change (∏ i, d i ^ (w.toAdd i + v.toAdd i) : Aˣ).val =
          (∏ i, d i ^ w.toAdd i : Aˣ).val * (∏ i, d i ^ v.toAdd i : Aˣ).val
        simp only [zpow_add, Finset.prod_mul_distrib, Units.val_mul] }

private theorem symplecticDiagonalTorusEval_single
    (A : Type u) [CommRing A] [Algebra K A] (d : Fin r → Aˣ) (w : Lattice) :
    symplecticDiagonalTorusEval K r A d (AddMonoidAlgebra.single w 1) =
      (∏ i, d i ^ w i : Aˣ).val := by
  rw [symplecticDiagonalTorusEval, AddMonoidAlgebra.lift_single]
  simp

private theorem symplecticDiagonalTorusEval_diagonal
    (A : Type u) [CommRing A] [Algebra K A] (d : Fin r → Aˣ) :
    (symplecticUniversalDiagonal K r).map (symplecticDiagonalTorusEval K r A d) =
      symplecticDiagonalMatrix d := by
  let f := symplecticDiagonalTorusEval K r A d
  rw [symplecticUniversalDiagonal, Matrix.diagonal_map (f := f) (map_zero f),
    symplecticDiagonalMatrix]
  congr 1
  funext i
  change f (AddMonoidAlgebra.single (symplecticDiagonalWeight r i) 1) = _
  rw [symplecticDiagonalTorusEval_single]
  rcases i with i | i
  · change (∏ j, d j ^ (Pi.single i 1 : Lattice) j : Aˣ).val = (d i).val
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ h
      simp [Pi.single_eq_of_ne h]
    · simp
  · change (∏ j, d j ^ (-(Pi.single i 1 : Lattice) j) : Aˣ).val = ((d i)⁻¹ : Aˣ).val
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ h
      simp [Pi.single_eq_of_ne h]
    · simp

/-- The diagonal torus maps onto precisely the diagonal symplectic matrices
over each commutative value algebra.

Blueprint: classical_and_exceptional_groups.symplectic_diagonal_torus
-/
theorem symplecticDiagonalTorusInclusion_range_iff
    (A : Type u) [CommRing A] [Algebra K A] (g : Matrix.symplecticGroup (Fin r) A) :
    (∃ p : Scheme.asOver (Spec (CommRingCat.of A)) (Spec (CommRingCat.of K)) ⟶
        (symplecticDiagonalTorus K r).X,
      symplecticMatrixPointEquiv K A r
        (p ≫ (symplecticDiagonalTorusInclusion K r).hom.hom) = g) ↔ g.val.IsDiag := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨e, rfl⟩ := (AlgebraicGeometry.Spec.mapMulEquiv
      (R := K) (S := H) (T := A)).surjective p
    have hm := symplecticDiagonalTorusInclusion_point_matrix K r A e.ofConv
    dsimp only at hm
    rw [toConv_ofConv] at hm
    have heq : g.val = (symplecticUniversalDiagonal K r).map e.ofConv :=
      (congrArg Subtype.val hp).symm.trans hm
    rw [heq, symplecticUniversalDiagonal, Matrix.diagonal_map (f := e.ofConv) (map_zero _)]
    exact Matrix.isDiag_diagonal _
  · intro hg
    obtain ⟨d, hd⟩ := (exists_symplecticDiagonalMatrix_iff g.val g.property).mpr hg
    let e := symplecticDiagonalTorusEval K r A d
    refine ⟨AlgebraicGeometry.Spec.mapMulEquiv (toConv e), Subtype.ext ?_⟩
    exact (symplecticDiagonalTorusInclusion_point_matrix K r A e).trans
      ((symplecticDiagonalTorusEval_diagonal K r A d).trans hd)

/-- The symplectic matrices that centralize the diagonal torus after all
scalar extensions are exactly the points of that torus.

Blueprint: classical_and_exceptional_groups.symplectic_diagonal_torus
-/
theorem symplecticDiagonalTorusInclusion_centralizer
    (A : Type u) [CommRing A] [Algebra K A] (g : Matrix.symplecticGroup (Fin r) A) :
    (∀ (B : Type u) [CommRing B] [Algebra A B] [Algebra K B] [IsScalarTower K A B]
      (p : Scheme.asOver (Spec (CommRingCat.of B)) (Spec (CommRingCat.of K)) ⟶
        (symplecticDiagonalTorus K r).X),
      Commute (g.val.map (algebraMap A B))
        (symplecticMatrixPointEquiv K B r
          (p ≫ (symplecticDiagonalTorusInclusion K r).hom.hom)).val) ↔
    ∃ p : Scheme.asOver (Spec (CommRingCat.of A)) (Spec (CommRingCat.of K)) ⟶
        (symplecticDiagonalTorus K r).X,
      symplecticMatrixPointEquiv K A r
        (p ≫ (symplecticDiagonalTorusInclusion K r).hom.hom) = g := by
  rw [symplecticDiagonalTorusInclusion_range_iff]
  constructor
  · intro h
    let B := AddMonoidAlgebra A Lattice
    let : Algebra K B := ((algebraMap A B).comp (algebraMap K A)).toAlgebra
    let : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq' rfl
    let d : Matrix.symplecticGroup (Fin r) B :=
      ⟨symplecticUniversalDiagonal A r, symplecticUniversalDiagonal_mem A r⟩
    obtain ⟨p, hp⟩ := (symplecticDiagonalTorusInclusion_range_iff K r B d).mpr
      (Matrix.isDiag_diagonal _)
    have hc := h B p
    rw [hp] at hc
    exact (commute_symplecticUniversalDiagonal_iff g.val).mp hc
  · intro hg B _ _ _ _ p
    let y := symplecticMatrixPointEquiv K B r
      (p ≫ (symplecticDiagonalTorusInclusion K r).hom.hom)
    have hy : y.val.IsDiag := (symplecticDiagonalTorusInclusion_range_iff K r B y).mp ⟨p, rfl⟩
    have hx : (g.val.map (algebraMap A B)).IsDiag := by
      intro i j hij
      rw [Matrix.map_apply, hg hij, map_zero]
    change Commute (g.val.map (algebraMap A B)) y.val
    rw [← (Matrix.isDiag_iff_diagonal_diag _).mp hx,
      ← (Matrix.isDiag_iff_diagonal_diag _).mp hy]
    change _ * _ = _ * _
    simp only [Matrix.diagonal_mul_diagonal, mul_comm]

end Langlands.ClassicalAndExceptionalGroups
