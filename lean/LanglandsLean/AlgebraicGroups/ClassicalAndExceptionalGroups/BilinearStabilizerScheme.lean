import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Scheme
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Basic
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Tactic.NoncommRing

/-! # Bilinear form stabilizers in the affine general linear group -/

noncomputable section

open CategoryTheory AlgebraicGeometry Matrix WithConv
open scoped TensorProduct Matrix CategoryTheory.MonObj

namespace Langlands.ClassicalAndExceptionalGroups

open TauCeti.GeneralLinear

universe u
variable {R : Type u} [CommRing R] {n : ℕ}

local notation "H" => coordinateHopfAlgebra R n
local notation "X" => genericMatrix R n

private def bilinearDefect (J : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) H :=
  X * J.map (algebraMap R H) * Xᵀ - J.map (algebraMap R H)

private def bilinearDefectEntries (J : Matrix (Fin n) (Fin n) R) : Set H :=
  Set.range fun p : Fin n × Fin n ↦ bilinearDefect J p.1 p.2

private theorem map_bilinearDefect {T : Type*} [CommRing T] [Algebra R T]
    (J : Matrix (Fin n) (Fin n) R) (f : H →ₐ[R] T) :
    (bilinearDefect J).map f =
      (X).map f * J.map (algebraMap R T) * ((X).map f)ᵀ - J.map (algebraMap R T) := by
  have hJ : (J.map (algebraMap R H)).map f = J.map (algebraMap R T) := by
    ext i j
    exact f.commutes (J i j)
  rw [← AlgHom.mapMatrix_apply, bilinearDefect, map_sub, map_mul, map_mul]
  simp only [AlgHom.mapMatrix_apply, Matrix.transpose_map, hJ]

private theorem matrix_mul_mem_ideal {T : Type*} [CommRing T] (I : Ideal T)
    (A B : Matrix (Fin n) (Fin n) T) (hB : ∀ i j, B i j ∈ I) (i j : Fin n) :
    (A * B) i j ∈ I := by
  rw [Matrix.mul_apply]
  exact I.sum_mem fun k _ ↦ I.mul_mem_left (A i k) (hB k j)

private theorem matrix_mul_mem_ideal' {T : Type*} [CommRing T] (I : Ideal T)
    (A B : Matrix (Fin n) (Fin n) T) (hA : ∀ i j, A i j ∈ I) (i j : Fin n) :
    (A * B) i j ∈ I := by
  rw [Matrix.mul_apply]
  exact I.sum_mem fun k _ ↦ I.mul_mem_right (B k j) (hA i k)

private theorem comul_bilinearDefect_mem (J : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    Coalgebra.comul (R := R) (bilinearDefect J i j) ∈
      Ideal.leftTensorIdeal R H (Ideal.span (bilinearDefectEntries J)) ⊔
        Ideal.rightTensorIdeal R H (Ideal.span (bilinearDefectEntries J)) := by
  let I := Ideal.span (bilinearDefectEntries J)
  let L : H →ₐ[R] H ⊗[R] H := Algebra.TensorProduct.includeLeft
  let U : H →ₐ[R] H ⊗[R] H := Algebra.TensorProduct.includeRight
  let Δ := Bialgebra.comulAlgHom R H
  let K := Ideal.leftTensorIdeal R H I ⊔ Ideal.rightTensorIdeal R H I
  have hentry (p q : Fin n) : bilinearDefect J p q ∈ I :=
    Ideal.subset_span ⟨(p, q), rfl⟩
  have hL (p q : Fin n) : (bilinearDefect J).map L p q ∈ K :=
    (show Ideal.leftTensorIdeal R H I ≤ K from le_sup_left)
      (Ideal.includeLeft_mem_leftTensorIdeal R H (hentry p q))
  have hU (p q : Fin n) : (bilinearDefect J).map U p q ∈ K :=
    (show Ideal.rightTensorIdeal R H I ≤ K from le_sup_right)
      (Ideal.includeRight_mem_rightTensorIdeal R H (hentry p q))
  have hΔ : (bilinearDefect J).map Δ =
      (X).map L * (bilinearDefect J).map U * ((X).map L)ᵀ + (bilinearDefect J).map L := by
    rw [map_bilinearDefect, map_bilinearDefect J U, map_bilinearDefect J L]
    rw [show (X).map Δ = (X).map L * (X).map U from map_comul_genericMatrix R n, transpose_mul]
    noncomm_ring
  change ((bilinearDefect J).map Δ) i j ∈ K
  rw [hΔ]
  exact K.add_mem (matrix_mul_mem_ideal' K _ _ (matrix_mul_mem_ideal K _ _ hU) i j) (hL i j)

private theorem counit_bilinearDefect (J : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    Coalgebra.counit (R := R) (bilinearDefect J i j) = 0 := by
  change ((bilinearDefect J).map (Bialgebra.counitAlgHom R H)) i j = 0
  rw [map_bilinearDefect, map_counit_genericMatrix]
  simp

private theorem antipode_bilinearDefect_mem (J : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    HopfAlgebra.antipode R (bilinearDefect J i j) ∈ Ideal.span (bilinearDefectEntries J) := by
  let I := Ideal.span (bilinearDefectEntries J)
  let N := X⁻¹
  let S := HopfAlgebra.antipodeAlgHom (R := R) (A := H)
  have hNX : N * X = 1 := Matrix.nonsing_inv_mul _ (isUnit_det_genericMatrix R n)
  have hXT : Xᵀ * Nᵀ = 1 := by rw [← Matrix.transpose_mul, hNX, Matrix.transpose_one]
  have hS : (bilinearDefect J).map S = -(N * bilinearDefect J * Nᵀ) := by
    rw [map_bilinearDefect, map_antipode_genericMatrix]
    change N * J.map (algebraMap R H) * Nᵀ - J.map (algebraMap R H) = _
    calc
      _ = -((N * X) * J.map (algebraMap R H) * (Xᵀ * Nᵀ) -
          N * J.map (algebraMap R H) * Nᵀ) := by rw [hNX, hXT, one_mul, mul_one, neg_sub]
      _ = _ := by unfold bilinearDefect; noncomm_ring
  have hentry (p q : Fin n) : bilinearDefect J p q ∈ I :=
    Ideal.subset_span ⟨(p, q), rfl⟩
  change ((bilinearDefect J).map S) i j ∈ I
  rw [hS, Matrix.neg_apply]
  exact I.neg_mem (matrix_mul_mem_ideal' I _ _ (matrix_mul_mem_ideal I _ _ hentry) i j)

/-- The Hopf ideal of the matrix equations defining the stabilizer of a
bilinear form. -/
def bilinearStabilizerHopfIdeal (J : Matrix (Fin n) (Fin n) R) : TauCeti.HopfIdeal R H :=
  TauCeti.HopfIdeal.ofSpan (bilinearDefectEntries J)
    (by
      intro x hx
      obtain ⟨p, rfl⟩ := hx
      exact comul_bilinearDefect_mem J p.1 p.2)
    (by
      intro x hx
      obtain ⟨p, rfl⟩ := hx
      exact counit_bilinearDefect J p.1 p.2)
    (by
      intro x hx
      obtain ⟨p, rfl⟩ := hx
      exact antipode_bilinearDefect_mem J p.1 p.2)

/-- The coordinate Hopf algebra of the closed bilinear-form stabilizer. -/
abbrev bilinearStabilizerCoordinateHopfAlgebra (J : Matrix (Fin n) (Fin n) R) :
    CommHopfAlgCat.{u} R :=
  CommHopfAlgCat.quotient H (bilinearStabilizerHopfIdeal J)

/-- The universal matrix of the stabilizer in its quotient coordinate algebra. -/
def bilinearStabilizerGenericMatrix (J : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) (bilinearStabilizerCoordinateHopfAlgebra J) :=
  (X).map (Ideal.Quotient.mkₐ R (bilinearStabilizerHopfIdeal J).toIdeal)

theorem isUnit_det_bilinearStabilizerGenericMatrix (J : Matrix (Fin n) (Fin n) R) :
    IsUnit (bilinearStabilizerGenericMatrix J).det := by
  rw [bilinearStabilizerGenericMatrix, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
  exact (isUnit_det_genericMatrix R n).map _

theorem bilinearStabilizerGenericMatrix_preserves (J : Matrix (Fin n) (Fin n) R) :
    let Y := bilinearStabilizerGenericMatrix J
    let J' := J.map (algebraMap R (bilinearStabilizerCoordinateHopfAlgebra J))
    Y * J' * Yᵀ = J' := by
  dsimp only
  let I := bilinearStabilizerHopfIdeal J
  let q := Ideal.Quotient.mkₐ R I.toIdeal
  have h : (bilinearDefect J).map q = 0 := by
    ext i j
    change q (bilinearDefect J i j) = 0
    rw [show q = Ideal.Quotient.mkₐ R I.toIdeal from rfl, Ideal.Quotient.mkₐ_eq_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(i, j), rfl⟩)
  rw [map_bilinearDefect] at h
  exact sub_eq_zero.mp h

private theorem bilinearStabilizerHopfIdeal_le_ker {D : CommHopfAlgCat.{u} R}
    (J : Matrix (Fin n) (Fin n) R) (f : H ⟶ D)
    (h : let Y := (X).map f.hom.toAlgHom
         let J' := J.map (algebraMap R D)
         Y * J' * Yᵀ = J') :
    (bilinearStabilizerHopfIdeal J).toIdeal ≤ RingHom.ker f.hom.toAlgHom.toRingHom := by
  change Ideal.span (bilinearDefectEntries J) ≤ _
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨i, j⟩, rfl⟩
  have he : (bilinearDefect J).map f.hom.toAlgHom = 0 := by
    rw [map_bilinearDefect]
    exact sub_eq_zero.mpr h
  exact congrArg (fun m : Matrix (Fin n) (Fin n) D ↦ m i j) he

/-- A Hopf algebra morphism whose universal matrix preserves the form
factors through the stabilizer coordinate algebra. -/
def bilinearStabilizerLift {D : CommHopfAlgCat.{u} R}
    (J : Matrix (Fin n) (Fin n) R) (f : H ⟶ D)
    (h : let Y := (X).map f.hom.toAlgHom
         let J' := J.map (algebraMap R D)
         Y * J' * Yᵀ = J') :
    bilinearStabilizerCoordinateHopfAlgebra J ⟶ D :=
  TauCeti.CommHopfAlgCat.liftQuotient (bilinearStabilizerHopfIdeal J) f
    (bilinearStabilizerHopfIdeal_le_ker J f h)

theorem bilinearStabilizerLift_surjective {D : CommHopfAlgCat.{u} R}
    (J : Matrix (Fin n) (Fin n) R) (f : H ⟶ D) (h)
    (hf : Function.Surjective f.hom) :
    Function.Surjective (bilinearStabilizerLift J f h).hom :=
  TauCeti.CommHopfAlgCat.liftQuotient_surjective_of_surjective _ _ _ hf

theorem map_bilinearStabilizerGenericMatrix_lift {D : CommHopfAlgCat.{u} R}
    (J : Matrix (Fin n) (Fin n) R) (f : H ⟶ D) (h) :
    (bilinearStabilizerGenericMatrix J).map (bilinearStabilizerLift J f h).hom.toAlgHom =
      (X).map f.hom.toAlgHom := by
  apply Matrix.ext
  intro i j
  exact TauCeti.CommHopfAlgCat.liftQuotient_mk (bilinearStabilizerHopfIdeal J) f
    (bilinearStabilizerHopfIdeal_le_ker J f h) (X i j)

/-- The closed subgroup scheme of the general linear group cut out by
the equation $XJX^{\mathsf T}=J$.

Blueprint: classical_and_exceptional_groups.bilinear_stabilizer_scheme
-/
abbrev bilinearStabilizerScheme (J : Matrix (Fin n) (Fin n) R) :
    Grp (Over (Spec (CommRingCat.of R))) :=
  TauCeti.CommHopfAlgCat.quotientSpec H (bilinearStabilizerHopfIdeal J)

/-- The inclusion of the stabilizer in the general linear group. -/
def bilinearStabilizerInclusion (J : Matrix (Fin n) (Fin n) R) :
    bilinearStabilizerScheme J ⟶ TauCeti.GeneralLinear.groupScheme R n :=
  TauCeti.CommHopfAlgCat.quotientSpecι H (bilinearStabilizerHopfIdeal J)

instance (J : Matrix (Fin n) (Fin n) R) :
    IsClosedImmersion (bilinearStabilizerInclusion J).hom.hom.left :=
  TauCeti.CommHopfAlgCat.isClosedImmersion_quotientSpecι H (bilinearStabilizerHopfIdeal J)

section Points

variable (A : Type u) [CommRing A] [Algebra R A]
variable (J : Matrix (Fin n) (Fin n) R)

local notation "I" => bilinearStabilizerHopfIdeal J
local notation "QH" => bilinearStabilizerCoordinateHopfAlgebra J
local notation "pt" => Scheme.asOver (Spec (CommRingCat.of A)) (Spec (CommRingCat.of R))

/-- The points of the bilinear stabilizer, expressed by coordinate evaluation. -/
def stabilizerQuotientPoints : (pt ⟶ (bilinearStabilizerScheme J).X) ≃*
    WithConv (QH →ₐ[R] A) :=
  (TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation QH A rfl).symm

theorem stabilizerQuotientPoints_left (p : pt ⟶ (bilinearStabilizerScheme J).X) :
    p.left = Spec.map (CommRingCat.ofHom (stabilizerQuotientPoints A J p).ofConv.toRingHom) := by
  let f := stabilizerQuotientPoints A J p
  have h := TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation_apply_left QH A rfl rfl f
  change ((stabilizerQuotientPoints A J).symm f).left =
    Spec.map (CommRingCat.ofHom f.ofConv.toRingHom) ≫ eqToHom rfl at h
  rw [(stabilizerQuotientPoints A J).symm_apply_apply p, eqToHom_refl, Category.comp_id] at h
  exact h

/-- A point of the closed stabilizer is read as an invertible matrix by
restricting its algebra homomorphism to the general linear coordinates. -/
def bilinearStabilizerMatrixPointHom : (pt ⟶ (bilinearStabilizerScheme J).X) →*
    Matrix.GeneralLinearGroup (Fin n) A :=
  (pointsMulEquiv (R := R) (A := A) n).toMonoidHom.comp
    ((BialgHom.mapDomain (CommHopfAlgCat.mkQuotient H I).hom).comp
      (stabilizerQuotientPoints A J).toMonoidHom)

theorem map_bilinearStabilizerGenericMatrix_point
    (p : pt ⟶ (bilinearStabilizerScheme J).X) :
    (bilinearStabilizerGenericMatrix J).map (stabilizerQuotientPoints A J p).ofConv =
      (bilinearStabilizerMatrixPointHom A J p).val := by
  let q := (CommHopfAlgCat.mkQuotient H I).hom
  let f := BialgHom.mapDomain q (stabilizerQuotientPoints A J p)
  have h : (X).map f.ofConv = (pointsMulEquiv (R := R) (A := A) n f).val := by
    simpa only [toConv_ofConv, pointsMulEquiv_apply] using
      map_genericMatrix_eq_coe_pointToGeneralLinear n f.ofConv
  change _ = (pointsMulEquiv (R := R) (A := A) n f).val
  rw [← h]
  apply Matrix.ext
  intro i j
  change (stabilizerQuotientPoints A J p).ofConv (Ideal.Quotient.mkₐ R (I).toIdeal (X i j)) =
    (stabilizerQuotientPoints A J p).ofConv (q (X i j))
  exact congrArg (stabilizerQuotientPoints A J p).ofConv
    (CommHopfAlgCat.mkQuotient_apply H I (X i j)).symm

/-- The matrix of a point of the bilinear stabilizer determines the point.

Blueprint: classical_and_exceptional_groups.bilinear_stabilizer_scheme
-/
theorem injective_bilinearStabilizerMatrixPointHom :
    Function.Injective (bilinearStabilizerMatrixPointHom A J) :=
  (pointsMulEquiv (R := R) (A := A) n).injective.comp
    ((BialgHom.mapDomain_injective_of_surjective _ (by
      intro x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective R (I).toIdeal x
      exact ⟨y, CommHopfAlgCat.mkQuotient_apply H I y⟩)).comp
        (stabilizerQuotientPoints A J).injective)

/-- The matrix point map is the map induced by the closed immersion. -/
theorem bilinearStabilizerMatrixPointHom_apply
    (p : pt ⟶ (bilinearStabilizerScheme J).X) :
    bilinearStabilizerMatrixPointHom A J p =
      schemePointsMulEquiv n A (p ≫ (bilinearStabilizerInclusion J).hom.hom) := by
  let q := stabilizerQuotientPoints A J p
  let jQ := (CommHopfAlgCat.mkQuotient H I).hom
  have hp : AlgebraicGeometry.Spec.mapMulEquiv q = p :=
    (stabilizerQuotientPoints A J).symm_apply_apply p
  have h := TauCeti.CommHopfAlgCat.mapMulEquiv_mapDomain (CommAlgCat.of R A) jQ q
  rw [hp] at h
  change groupSchemePointMulEquiv n A (BialgHom.mapDomain jQ q) =
    p ≫ (bilinearStabilizerInclusion J).hom.hom at h
  rw [← h, schemePointsMulEquiv_groupSchemePointMulEquiv]
  rfl

private theorem stabilizer_equations_iff
    (f : WithConv (H →ₐ[R] A)) :
    let g := (pointsMulEquiv (R := R) (A := A) n f).val
    g * J.map (algebraMap R A) * gᵀ = J.map (algebraMap R A) ↔
      ∀ x ∈ (I).toIdeal, f.ofConv x = 0 := by
  dsimp only
  have hmatrix : (X).map f.ofConv = (pointsMulEquiv (R := R) (A := A) n f).val := by
    simpa only [toConv_ofConv, pointsMulEquiv_apply] using
      map_genericMatrix_eq_coe_pointToGeneralLinear n f.ofConv
  rw [← hmatrix, ← sub_eq_zero, ← map_bilinearDefect]
  constructor
  · intro h
    have hI : (I).toIdeal ≤ RingHom.ker f.ofConv.toRingHom := by
      change Ideal.span (bilinearDefectEntries J) ≤ RingHom.ker f.ofConv.toRingHom
      apply Ideal.span_le.mpr
      rintro _ ⟨p, rfl⟩
      exact congrArg (fun M : Matrix (Fin n) (Fin n) A ↦ M p.1 p.2) h
    exact fun x hx ↦ hI hx
  · intro h
    ext i j
    exact h (bilinearDefect J i j) (Ideal.subset_span ⟨(i, j), rfl⟩)

/-- Evaluation of the coordinate algebra at a matrix preserving the form. -/
def bilinearStabilizerEval (g : Matrix.GeneralLinearGroup (Fin n) A)
    (hg : g.val * J.map (algebraMap R A) * g.valᵀ = J.map (algebraMap R A)) :
    QH →ₐ[R] A :=
  let e := pointsMulEquiv (R := R) (A := A) n
  let f := e.symm g
  Ideal.Quotient.liftₐ (I).toIdeal f.ofConv
    ((stabilizer_equations_iff A J f).mp (by rw [show e f = g from e.apply_symm_apply g]; exact hg))

theorem map_bilinearStabilizerGenericMatrix_eval
    (g : Matrix.GeneralLinearGroup (Fin n) A)
    (hg : g.val * J.map (algebraMap R A) * g.valᵀ = J.map (algebraMap R A)) :
    (bilinearStabilizerGenericMatrix J).map (bilinearStabilizerEval A J g hg) = g.val := by
  let e := pointsMulEquiv (R := R) (A := A) n
  let f := e.symm g
  have he : (X).map f.ofConv = g.val := by
    have h := map_genericMatrix_eq_coe_pointToGeneralLinear n f.ofConv
    rw [toConv_ofConv, ← pointsMulEquiv_apply, show e f = g from e.apply_symm_apply g] at h
    exact h
  rw [← he]
  ext i j
  have hf : ∀ x ∈ (I).toIdeal, f.ofConv x = 0 :=
    (stabilizer_equations_iff A J f).mp (by rw [show e f = g from e.apply_symm_apply g]; exact hg)
  exact DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp (I).toIdeal f.ofConv hf) ((X) i j)

/-- Two maps from the stabilizer coordinate algebra agree if they agree on
its universal matrix. -/
theorem bilinearStabilizerCoordinate_ext {f g : QH →ₐ[R] A}
    (h : (bilinearStabilizerGenericMatrix J).map f = (bilinearStabilizerGenericMatrix J).map g) :
    f = g := by
  let q := Ideal.Quotient.mkₐ R (I).toIdeal
  have he : f.comp q = g.comp q := coordinateHopfAlgebra_algHom_ext R n (by
    intro i j
    have h' := congrArg (fun M : Matrix (Fin n) (Fin n) A ↦ M i j) h
    change (f.comp q) ((X) i j) = (g.comp q) ((X) i j) at h'
    rwa [genericMatrix_apply] at h')
  ext x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective R (I).toIdeal x
  exact DFunLike.congr_fun he y

/-- The invertible matrices read from the scheme-valued points of the
stabilizer are exactly the matrices preserving the given form.

Blueprint: classical_and_exceptional_groups.bilinear_stabilizer_scheme
-/
theorem mem_range_bilinearStabilizerMatrixPointHom_iff
    (g : Matrix.GeneralLinearGroup (Fin n) A) :
    g ∈ (bilinearStabilizerMatrixPointHom A J).range ↔
      g.val * J.map (algebraMap R A) * g.valᵀ = J.map (algebraMap R A) := by
  let e := pointsMulEquiv (R := R) (A := A) n
  let q := CommHopfAlgCat.mkQuotient H I
  let f := e.symm g
  have hg : e f = g := e.apply_symm_apply g
  constructor
  · rintro ⟨p, rfl⟩
    let f' := BialgHom.mapDomain q.hom (stabilizerQuotientPoints A J p)
    apply (stabilizer_equations_iff A J f').mpr
    intro x hx
    change (stabilizerQuotientPoints A J p).ofConv (q.hom x) = 0
    rw [CommHopfAlgCat.mkQuotient_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  · intro he
    have hf : ∀ x ∈ (I).toIdeal, f.ofConv x = 0 :=
      (stabilizer_equations_iff A J f).mp (by rw [show e f = g from hg]; exact he)
    let f' : WithConv (QH →ₐ[R] A) := toConv (Ideal.Quotient.liftₐ (I).toIdeal f.ofConv hf)
    refine ⟨(stabilizerQuotientPoints A J).symm f', ?_⟩
    change e (BialgHom.mapDomain q.hom
      (stabilizerQuotientPoints A J ((stabilizerQuotientPoints A J).symm f'))) = g
    rw [MulEquiv.apply_symm_apply, ← hg]
    apply congrArg e
    apply WithConv.ofConv_injective
    ext x
    change f'.ofConv (q.hom x) = f.ofConv x
    rw [CommHopfAlgCat.mkQuotient_apply]
    exact DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp (I).toIdeal f.ofConv hf) x

end Points

/-- The standard alternating form in the indexing of the general linear
coordinate Hopf algebra. -/
def symplecticFormMatrix (R : Type u) [CommRing R] (r : ℕ) :
    Matrix (Fin (r + r)) (Fin (r + r)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.J (Fin r) R)

/-- The split symplectic group scheme of rank $r$, with the same standard
alternating form as Mathlib's symplectic matrix group. -/
abbrev symplecticGroupScheme (R : Type u) [CommRing R] (r : ℕ) :
    Grp (Over (Spec (CommRingCat.of R))) :=
  bilinearStabilizerScheme (symplecticFormMatrix R r)

end Langlands.ClassicalAndExceptionalGroups
