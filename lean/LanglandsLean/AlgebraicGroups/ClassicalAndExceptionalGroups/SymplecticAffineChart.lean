import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.BilinearStabilizerScheme
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticBlockChart

/-! # The coordinate algebra of the symplectic open chart -/

noncomputable section

open Matrix WithConv
open TauCeti.GeneralLinear
open scoped Matrix

namespace Langlands.ClassicalAndExceptionalGroups

universe u

/-- The independent entries of a symmetric matrix, including the diagonal. -/
def SymmetricEntryIndex (r : ℕ) :=
  {p : Fin r × Fin r // p.1 ≤ p.2}

private def symmetricMatrixFromUpper {r : ℕ} {T : Type*}
    (f : SymmetricEntryIndex r → T) : Matrix (Fin r) (Fin r) T :=
  fun i j ↦ f ⟨(min i j, max i j), min_le_max⟩

private theorem symmetricMatrixFromUpper_transpose {r : ℕ} {T : Type*}
    (f : SymmetricEntryIndex r → T) :
    (symmetricMatrixFromUpper f)ᵀ = symmetricMatrixFromUpper f := by
  ext i j
  simp [symmetricMatrixFromUpper, min_comm, max_comm]

private theorem symmetricMatrixFromUpper_entry {r : ℕ} {T : Type*}
    (f : SymmetricEntryIndex r → T) (p : SymmetricEntryIndex r) :
    symmetricMatrixFromUpper f p.val.1 p.val.2 = f p := by
  simp [symmetricMatrixFromUpper, min_eq_left p.property, max_eq_right p.property]
  rfl

private theorem symmetricMatrixFromUpper_recover {r : ℕ} {T : Type*}
    (m : Matrix (Fin r) (Fin r) T) (h : mᵀ = m) :
    symmetricMatrixFromUpper (fun p ↦ m p.val.1 p.val.2) = m := by
  ext i j
  by_cases hij : i ≤ j
  · simp [symmetricMatrixFromUpper, min_eq_left hij, max_eq_right hij]
  · have hji : j ≤ i := le_of_not_ge hij
    simpa only [symmetricMatrixFromUpper, min_eq_right hji, max_eq_left hji, Matrix.transpose_apply] using
      congrArg (fun a : Matrix (Fin r) (Fin r) T ↦ a i j) h

variable (R : Type u) [CommRing R] (r : ℕ)

local notation "l" => Fin r
local notation "n" => Fin (r + r)
local notation "L" => coordinateHopfAlgebra R r

/-- The coordinate algebra of the symplectic group scheme. -/
abbrev symplecticCoordinateAlgebra : CommHopfAlgCat.{u} R :=
  bilinearStabilizerCoordinateHopfAlgebra (symplecticFormMatrix R r)

local notation "S" => symplecticCoordinateAlgebra R r
local notation "M" T => Matrix (l ⊕ l) (l ⊕ l) T

/-- Reindex square matrices by the two symplectic blocks. -/
def toSymplecticBlocks (T : Type*) [CommRing T] :
    Matrix n n T ≃ₐ[T] M T :=
  Matrix.reindexAlgEquiv T T finSumFinEquiv.symm

theorem toSymplecticBlocks_map {A B : Type*} [CommRing A] [CommRing B]
    (f : A → B) (g : Matrix n n A) :
    (toSymplecticBlocks r A g).map f = toSymplecticBlocks r B (g.map f) :=
  rfl

private theorem toSymplecticBlocks_symplecticFormMatrix (T : Type*) [CommRing T] [Algebra R T] :
    toSymplecticBlocks r T ((symplecticFormMatrix R r).map (algebraMap R T)) = Matrix.J l T := by
  rw [← toSymplecticBlocks_map]
  have h : toSymplecticBlocks r R (symplecticFormMatrix R r) = Matrix.J l R :=
    (Matrix.reindex finSumFinEquiv finSumFinEquiv).symm_apply_apply _
  rw [h, Matrix.map_J]

theorem toSymplecticBlocks_mem_iff {T : Type*} [CommRing T] [Algebra R T]
    (g : Matrix n n T) :
    toSymplecticBlocks r T g ∈ Matrix.symplecticGroup l T ↔
      let J' := (symplecticFormMatrix R r).map (algebraMap R T)
      g * J' * gᵀ = J' := by
  dsimp only
  let E := toSymplecticBlocks r T
  let J' := (symplecticFormMatrix R r).map (algebraMap R T)
  have ht : E gᵀ = (E g)ᵀ := (Matrix.transpose_reindex _ _ g).symm
  have hJ : E J' = Matrix.J l T := toSymplecticBlocks_symplecticFormMatrix R r T
  rw [SymplecticGroup.mem_iff]
  change E g * Matrix.J l T * (E g)ᵀ = Matrix.J l T ↔ g * J' * gᵀ = J'
  rw [← hJ, ← ht, ← show E (g * J' * gᵀ) = E g * E J' * E gᵀ by simp only [map_mul]]
  exact E.injective.eq_iff

/-- The universal symplectic matrix indexed by its two blocks. -/
def symplecticGenericBlockMatrix : M S :=
  toSymplecticBlocks r S (bilinearStabilizerGenericMatrix (symplecticFormMatrix R r))

theorem symplecticGenericBlockMatrix_mem :
    symplecticGenericBlockMatrix R r ∈ Matrix.symplecticGroup l S :=
  (toSymplecticBlocks_mem_iff R r _).mpr
    (bilinearStabilizerGenericMatrix_preserves (symplecticFormMatrix R r))

/-- The regular function whose nonvanishing defines the block chart. -/
def symplecticUpperLeftDeterminant : S :=
  (symplecticGenericBlockMatrix R r).toBlocks₁₁.det

/-- The coordinate algebra localized at the determinant of the upper-left block. -/
abbrev symplecticBlockChartAlgebra :=
  Localization.Away (symplecticUpperLeftDeterminant R r)

/-- The polynomial algebra of the two symmetric shear parameters over
the general linear coordinate algebra. -/
abbrev symplecticBlockParameterAlgebra :=
  MvPolynomial (SymmetricEntryIndex r ⊕ SymmetricEntryIndex r) L

local notation "O" => symplecticBlockChartAlgebra R r
local notation "P" => symplecticBlockParameterAlgebra R r

/-- Evaluate the symplectic coordinate algebra at a symplectic matrix. -/
def symplecticEval {A : Type u} [CommRing A] [Algebra R A]
    (g : M A) (hg : g ∈ Matrix.symplecticGroup l A) : S →ₐ[R] A :=
  let a := Matrix.GeneralLinearGroup.mk'' g (SymplecticGroup.symplectic_det hg)
  let E := toSymplecticBlocks r A
  let b := Units.map E.symm.toMonoidHom a
  bilinearStabilizerEval A (symplecticFormMatrix R r) b
    ((toSymplecticBlocks_mem_iff R r _).mp (by
      change E (E.symm g) ∈ Matrix.symplecticGroup l A
      rw [E.apply_symm_apply]
      exact hg))

theorem symplecticGenericBlockMatrix_map_eval {A : Type u} [CommRing A] [Algebra R A]
    (g : M A) (hg : g ∈ Matrix.symplecticGroup l A) :
    (symplecticGenericBlockMatrix R r).map (symplecticEval R r g hg) = g := by
  rw [symplecticGenericBlockMatrix, toSymplecticBlocks_map, symplecticEval,
    map_bilinearStabilizerGenericMatrix_eval]
  exact (toSymplecticBlocks r A).apply_symm_apply g

theorem symplecticCoordinate_ext {A : Type u} [CommRing A] [Algebra R A]
    {f g : S →ₐ[R] A}
    (h : (symplecticGenericBlockMatrix R r).map f = (symplecticGenericBlockMatrix R r).map g) :
    f = g := by
  apply bilinearStabilizerCoordinate_ext A (symplecticFormMatrix R r)
  simp only [symplecticGenericBlockMatrix, toSymplecticBlocks_map] at h
  exact (toSymplecticBlocks r A).injective h

private def parameterUpperLeft : (Matrix l l P)ˣ :=
  Units.map ((algebraMap L P).mapMatrix.toMonoidHom)
    (Matrix.GeneralLinearGroup.mk'' (genericMatrix R r) (isUnit_det_genericMatrix R r))

private def parameterLowerShear : Matrix l l P :=
  symmetricMatrixFromUpper (MvPolynomial.X ∘ Sum.inl)

private def parameterUpperShear : Matrix l l P :=
  symmetricMatrixFromUpper (MvPolynomial.X ∘ Sum.inr)

private def symplecticParameterMatrix : M P :=
  symplecticBlockChartMatrix (parameterUpperLeft R r) (parameterLowerShear R r)
    (parameterUpperShear R r)

private theorem symplecticParameterMatrix_mem :
    symplecticParameterMatrix R r ∈ Matrix.symplecticGroup l P :=
  symplecticBlockChartMatrix_mem _ _ _ (symmetricMatrixFromUpper_transpose _)
    (symmetricMatrixFromUpper_transpose _)

private def parameterEval : S →ₐ[R] P :=
  symplecticEval R r (symplecticParameterMatrix R r) (symplecticParameterMatrix_mem R r)

private theorem parameterEval_det_isUnit :
    IsUnit (parameterEval R r (symplecticUpperLeftDeterminant R r)) := by
  let g := symplecticGenericBlockMatrix R r
  let f := parameterEval R r
  have hg : g.map f = symplecticParameterMatrix R r :=
    symplecticGenericBlockMatrix_map_eval R r _ _
  change IsUnit (f g.toBlocks₁₁.det)
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply]
  change IsUnit ((g.map f).toBlocks₁₁.det)
  rw [hg]
  change IsUnit ((parameterUpperLeft R r : Matrix l l P).det)
  exact Matrix.isUnits_det_units _

private def chartToParameters : O →ₐ[R] P :=
  IsLocalization.Away.liftAlgHom (symplecticUpperLeftDeterminant R r)
    (parameterEval_det_isUnit R r)

private def chartBlockMatrix : M O :=
  (symplecticGenericBlockMatrix R r).map (algebraMap S O)

private theorem chartBlockMatrix_mem :
    chartBlockMatrix R r ∈ Matrix.symplecticGroup l O :=
  SymplecticGroup.map_mem (symplecticGenericBlockMatrix_mem R r) (algebraMap S O)

private theorem chartBlockMatrix_det_isUnit : IsUnit (chartBlockMatrix R r).toBlocks₁₁.det := by
  let g := symplecticGenericBlockMatrix R r
  let f := IsScalarTower.toAlgHom R S O
  change IsUnit ((g.toBlocks₁₁.map f).det)
  rw [← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
  exact IsLocalization.Away.algebraMap_isUnit (symplecticUpperLeftDeterminant R r)

private def chartUpperLeft : (Matrix l l O)ˣ :=
  Matrix.GeneralLinearGroup.mk'' (chartBlockMatrix R r).toBlocks₁₁
    (chartBlockMatrix_det_isUnit R r)

private def chartLowerShear : Matrix l l O :=
  (chartBlockMatrix R r).toBlocks₂₁ * (((chartUpperLeft R r)⁻¹ : (Matrix l l O)ˣ) : Matrix l l O)

private def chartUpperShear : Matrix l l O :=
  (((chartUpperLeft R r)⁻¹ : (Matrix l l O)ˣ) : Matrix l l O) * (chartBlockMatrix R r).toBlocks₁₂

private theorem chart_reconstruct :
    (chartLowerShear R r)ᵀ = chartLowerShear R r ∧
    (chartUpperShear R r)ᵀ = chartUpperShear R r ∧
    symplecticBlockChartMatrix (chartUpperLeft R r) (chartLowerShear R r)
      (chartUpperShear R r) = chartBlockMatrix R r := by
  have hm := chartBlockMatrix_mem R r
  rw [← fromBlocks_toBlocks (chartBlockMatrix R r)] at hm
  simpa only [fromBlocks_toBlocks, chartLowerShear, chartUpperShear,
    show (chartUpperLeft R r : Matrix l l O) = (chartBlockMatrix R r).toBlocks₁₁ from rfl] using
    symplecticBlockChart_recover (chartUpperLeft R r) _ _ _ hm

private def parameterBaseEval : L →ₐ[R] O :=
  (generalLinearToPoint (R := R) r (chartUpperLeft R r)).ofConv

private def parametersToChart : P →ₐ[R] O :=
  MvPolynomial.aevalTower (parameterBaseEval R r)
    (Sum.elim (fun p ↦ chartLowerShear R r p.val.1 p.val.2)
      (fun p ↦ chartUpperShear R r p.val.1 p.val.2))

private theorem chartBlockMatrix_map_toParameters :
    (chartBlockMatrix R r).map (chartToParameters R r) = symplecticParameterMatrix R r := by
  calc
    _ = (symplecticGenericBlockMatrix R r).map (parameterEval R r) := by
      apply Matrix.ext
      intro i j
      let x := symplecticGenericBlockMatrix R r i j
      change chartToParameters R r (algebraMap S O x) = parameterEval R r x
      rw [chartToParameters, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
      rfl
    _ = _ := symplecticGenericBlockMatrix_map_eval R r _ _

private theorem parameterUpperLeft_map_parametersToChart :
    Units.map (parametersToChart R r).toRingHom.mapMatrix.toMonoidHom
      (parameterUpperLeft R r) = chartUpperLeft R r := by
  apply Units.ext
  have h : (genericMatrix R r).map (parameterBaseEval R r) =
      (chartUpperLeft R r : Matrix l l O) := by
    have he := map_genericMatrix_eq_coe_pointToGeneralLinear r (parameterBaseEval R r)
    rw [parameterBaseEval, toConv_ofConv, pointToGeneralLinear_generalLinearToPoint] at he
    exact he
  ext i j
  change parametersToChart R r (algebraMap L P (genericMatrix R r i j)) =
    (chartUpperLeft R r : Matrix l l O) i j
  rw [parametersToChart, MvPolynomial.aevalTower_algebraMap]
  exact congrArg (fun m : Matrix l l O ↦ m i j) h

private theorem parameterLowerShear_map_parametersToChart :
    (parameterLowerShear R r).map (parametersToChart R r) = chartLowerShear R r := by
  ext i j
  change parametersToChart R r (MvPolynomial.X (.inl ⟨(min i j, max i j), min_le_max⟩)) = _
  rw [parametersToChart, MvPolynomial.aevalTower_X]
  exact congrArg (fun m : Matrix l l O ↦ m i j)
    (symmetricMatrixFromUpper_recover (chartLowerShear R r) (chart_reconstruct R r).1)

private theorem parameterUpperShear_map_parametersToChart :
    (parameterUpperShear R r).map (parametersToChart R r) = chartUpperShear R r := by
  ext i j
  change parametersToChart R r (MvPolynomial.X (.inr ⟨(min i j, max i j), min_le_max⟩)) = _
  rw [parametersToChart, MvPolynomial.aevalTower_X]
  exact congrArg (fun m : Matrix l l O ↦ m i j)
    (symmetricMatrixFromUpper_recover (chartUpperShear R r) (chart_reconstruct R r).2.1)

private theorem map_symplecticBlockChartMatrix {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (a : (Matrix l l A)ˣ) (p q : Matrix l l A) :
    (symplecticBlockChartMatrix a p q).map f =
      symplecticBlockChartMatrix (Units.map f.mapMatrix.toMonoidHom a) (p.map f) (q.map f) := by
  have hmul (x y : Matrix l l A) : (x * y).map f = x.map f * y.map f :=
    f.mapMatrix.map_mul x y
  have hadd (x y : Matrix l l A) : (x + y).map f = x.map f + y.map f :=
    f.mapMatrix.map_add x y
  unfold symplecticBlockChartMatrix
  simp only [fromBlocks_map, hmul, hadd, Matrix.transpose_map]
  rw [← map_inv]
  rfl

private theorem parameterMatrix_map_parametersToChart :
    (symplecticParameterMatrix R r).map (parametersToChart R r) = chartBlockMatrix R r := by
  let g := parametersToChart R r
  calc
    _ = symplecticBlockChartMatrix
          (Units.map g.toRingHom.mapMatrix.toMonoidHom (parameterUpperLeft R r))
          ((parameterLowerShear R r).map g) ((parameterUpperShear R r).map g) :=
      map_symplecticBlockChartMatrix r g.toRingHom _ _ _
    _ = _ := by
      rw [show g = parametersToChart R r from rfl, parameterUpperLeft_map_parametersToChart,
        parameterLowerShear_map_parametersToChart, parameterUpperShear_map_parametersToChart]
      exact (chart_reconstruct R r).2.2

private theorem chartUpperLeft_map_toParameters :
    Units.map (chartToParameters R r).toRingHom.mapMatrix.toMonoidHom
      (chartUpperLeft R r) = parameterUpperLeft R r := by
  apply Units.ext
  exact congrArg Matrix.toBlocks₁₁ (chartBlockMatrix_map_toParameters R r)

private theorem chartLowerShear_map_toParameters :
    (chartLowerShear R r).map (chartToParameters R r) = parameterLowerShear R r := by
  let f := chartToParameters R r
  let a := parameterUpperLeft R r
  let p := parameterLowerShear R r
  have hc : (chartBlockMatrix R r).toBlocks₂₁.map f = p * (a : Matrix l l P) :=
    congrArg Matrix.toBlocks₂₁ (chartBlockMatrix_map_toParameters R r)
  have hi : ((((chartUpperLeft R r)⁻¹ : (Matrix l l O)ˣ) : Matrix l l O)).map f =
      ((a⁻¹ : (Matrix l l P)ˣ) : Matrix l l P) := by
    change ((Units.map (chartToParameters R r).toRingHom.mapMatrix.toMonoidHom
      ((chartUpperLeft R r)⁻¹) : (Matrix l l P)ˣ) : Matrix l l P) = _
    rw [map_inv, chartUpperLeft_map_toParameters]
  change ((chartBlockMatrix R r).toBlocks₂₁ * _).map f = p
  rw [← AlgHom.mapMatrix_apply, map_mul]
  simp only [AlgHom.mapMatrix_apply, hc, hi, mul_assoc, a.mul_inv, mul_one]

private theorem chartUpperShear_map_toParameters :
    (chartUpperShear R r).map (chartToParameters R r) = parameterUpperShear R r := by
  let f := chartToParameters R r
  let a := parameterUpperLeft R r
  let q := parameterUpperShear R r
  have hb : (chartBlockMatrix R r).toBlocks₁₂.map f = (a : Matrix l l P) * q :=
    congrArg Matrix.toBlocks₁₂ (chartBlockMatrix_map_toParameters R r)
  have hi : ((((chartUpperLeft R r)⁻¹ : (Matrix l l O)ˣ) : Matrix l l O)).map f =
      ((a⁻¹ : (Matrix l l P)ˣ) : Matrix l l P) := by
    change ((Units.map (chartToParameters R r).toRingHom.mapMatrix.toMonoidHom
      ((chartUpperLeft R r)⁻¹) : (Matrix l l P)ˣ) : Matrix l l P) = _
    rw [map_inv, chartUpperLeft_map_toParameters]
  change (_ * (chartBlockMatrix R r).toBlocks₁₂).map f = q
  rw [← AlgHom.mapMatrix_apply, map_mul]
  simp only [AlgHom.mapMatrix_apply, hb, hi, ← mul_assoc, a.inv_mul, one_mul]

private theorem parametersToChart_comp_chartToParameters :
    (parametersToChart R r).comp (chartToParameters R r) = AlgHom.id R O := by
  apply IsLocalization.algHom_ext (Submonoid.powers (symplecticUpperLeftDeterminant R r))
  apply symplecticCoordinate_ext R r
  change ((chartBlockMatrix R r).map (chartToParameters R r)).map (parametersToChart R r) =
    chartBlockMatrix R r
  rw [chartBlockMatrix_map_toParameters, parameterMatrix_map_parametersToChart]

private theorem chartToParameters_comp_parametersToChart :
    (chartToParameters R r).comp (parametersToChart R r) = AlgHom.id R P := by
  let f := chartToParameters R r
  apply MvPolynomial.algHom_ext'
  · apply coordinateHopfAlgebra_algHom_ext R r
    intro i j
    rw [← genericMatrix_apply]
    have hu := congrArg (Units.map f.toRingHom.mapMatrix.toMonoidHom)
      (parameterUpperLeft_map_parametersToChart R r)
    rw [chartUpperLeft_map_toParameters] at hu
    exact congrArg (fun a : (Matrix l l P)ˣ ↦ (a : Matrix l l P) i j) hu
  · rintro (p | p)
    · change f (parametersToChart R r (MvPolynomial.X (.inl p))) = _
      rw [parametersToChart, MvPolynomial.aevalTower_X]
      exact (congrArg (fun m : Matrix l l P ↦ m p.val.1 p.val.2)
        (chartLowerShear_map_toParameters R r)).trans (symmetricMatrixFromUpper_entry _ p)
    · change f (parametersToChart R r (MvPolynomial.X (.inr p))) = _
      rw [parametersToChart, MvPolynomial.aevalTower_X]
      exact (congrArg (fun m : Matrix l l P ↦ m p.val.1 p.val.2)
        (chartUpperShear_map_toParameters R r)).trans (symmetricMatrixFromUpper_entry _ p)

/-- Localizing the symplectic coordinate algebra at the determinant of
the upper-left block gives the general linear coordinate algebra with
two sets of independent symmetric entries adjoined.

Blueprint: classical_and_exceptional_groups.symplectic_affine_chart
-/
def symplecticBlockChartAlgEquiv : O ≃ₐ[R] P :=
  AlgEquiv.ofAlgHom (chartToParameters R r) (parametersToChart R r)
    (chartToParameters_comp_parametersToChart R r) (parametersToChart_comp_chartToParameters R r)

/-- The upper-left determinant takes the value one at the identity.

Blueprint: classical_and_exceptional_groups.symplectic_affine_chart
-/
theorem symplecticUpperLeftDeterminant_counit :
    Bialgebra.counitAlgHom R S (symplecticUpperLeftDeterminant R r) = 1 := by
  let f := Bialgebra.counitAlgHom R S
  have hg : (symplecticGenericBlockMatrix R r).map f = 1 := by
    rw [symplecticGenericBlockMatrix, toSymplecticBlocks_map, bilinearStabilizerGenericMatrix]
    rw [Matrix.map_map]
    change toSymplecticBlocks r R
      ((genericMatrix R (r + r)).map (Bialgebra.counitAlgHom R _)) = 1
    rw [map_counit_genericMatrix, map_one]
  change f (symplecticGenericBlockMatrix R r).toBlocks₁₁.det = 1
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply]
  change ((symplecticGenericBlockMatrix R r).map f).toBlocks₁₁.det = 1
  rw [hg, show (1 : M R).toBlocks₁₁ = 1 by ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply],
    Matrix.det_one]

end Langlands.ClassicalAndExceptionalGroups
