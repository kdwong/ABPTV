import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGeneralLinearUnimodular
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoBlockRadicalConjugation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAParabolicSplitTopology
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The modular character on the two-block Levi section -/

noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Operator NNReal ENNReal

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false

attribute [local instance] locallyCompactSpace_typeAGeneralLinear
  secondCountableTopology_typeAGeneralLinear

private def linearEquivToContinuousMulEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E ≃ₗ[ℝ] E) : Multiplicative E ≃ₜ* Multiplicative E where
  toFun x := Multiplicative.ofAdd (f x.toAdd)
  invFun x := Multiplicative.ofAdd (f.symm x.toAdd)
  left_inv _ := f.symm_apply_apply _
  right_inv _ := f.apply_symm_apply _
  map_mul' x y := f.map_add x.toAdd y.toAdd
  continuous_toFun := f.toContinuousLinearEquiv.continuous
  continuous_invFun := f.symm.toContinuousLinearEquiv.continuous

private theorem mulEquivHaarChar_linearEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace (Multiplicative E)] [BorelSpace (Multiplicative E)]
    (f : E ≃ₗ[ℝ] E) :
    (mulEquivHaarChar (linearEquivToContinuousMulEquiv f) : ℝ≥0∞) =
      ENNReal.ofReal |LinearMap.det f.toLinearMap| := by
  let U := Multiplicative E
  let a := linearEquivToContinuousMulEquiv f
  let μ : Measure U := Measure.haar
  let _ : MeasurableSpace E := ‹MeasurableSpace (Multiplicative E)›
  let _ : BorelSpace E := ‹BorelSpace (Multiplicative E)›
  let ν : Measure E := μ
  let : ν.IsAddHaarMeasure := {
    toIsFiniteMeasureOnCompacts := inferInstanceAs (IsFiniteMeasureOnCompacts μ)
    toIsAddLeftInvariant := ⟨fun x ↦ map_mul_left_eq_self μ (Multiplicative.ofAdd x)⟩
    toIsOpenPosMeasure := inferInstanceAs (Measure.IsOpenPosMeasure μ) }
  obtain ⟨K, hK, hKm⟩ := exists_compact_mem_nhds (1 : U)
  have hp : μ K ≠ 0 := (Measure.measure_pos_of_mem_nhds μ hKm).ne'
  have hfin : μ K ≠ ∞ := hK.measure_lt_top.ne
  have he := mulEquivHaarChar_smul_preimage μ (X := a '' K) a
  have hi : μ (a '' K) = ENNReal.ofReal |LinearMap.det f.toLinearMap| * μ K :=
    Measure.addHaar_image_linearMap ν f.toLinearMap K
  rw [Set.preimage_image_eq _ a.injective, hi] at he
  exact (ENNReal.mul_left_inj hp hfin).mp he

variable {A D J : Type*} [Fintype J] [LinearOrder J]
  [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]

local notation "R" => Matrix A D ℝ
local notation "U" => Multiplicative R
local notation "Q" => GL A ℝ × GL D ℝ
local notation "P[" m "]" => cocharacterMatrixStabilizer (B := ℝ) (m)
local notation "L[" m "]" => typeAParabolicLeviSubgroup (m)

theorem locallyCompactSpace_typeAParabolic (m : J → ℤ) : LocallyCompactSpace P[m] := by
  let S := Matrix.blockTriangularSubalgebra ℝ ℝ (fun i : J ↦ -m i)
  let _ : ChartedSpace ↥S P[m] := typeAParabolicChartedSpace m
  exact ChartedSpace.locallyCompactSpace ↥S P[m]

attribute [local instance] locallyCompactSpace_typeAParabolic

private theorem modularCharacter_typeAGeneralLinear_prod_eq_one (q : Q) :
    Measure.modularCharacter q = 1 := by
  borelize (GL A ℝ) (GL D ℝ)
  let μ : Measure (GL A ℝ) := Measure.haar
  let ν : Measure (GL D ℝ) := Measure.haar
  let : μ.IsMulRightInvariant := ⟨fun a ↦ by
    have h : Measure.modularCharacterFun a = 1 := modularCharacter_typeAGeneralLinear_eq_one a
    rw [Measure.map_right_mul_eq_modularCharacterFun_smul, h, one_smul]⟩
  let : ν.IsMulRightInvariant := ⟨fun d ↦ by
    have h : Measure.modularCharacterFun d = 1 := modularCharacter_typeAGeneralLinear_eq_one d
    rw [Measure.map_right_mul_eq_modularCharacterFun_smul, h, one_smul]⟩
  change Measure.modularCharacterFun q = 1
  rw [Measure.modularCharacterFun_eq_haarScalarFactor (μ.prod ν)]
  have heq (ζ : Measure Q) [IsFiniteMeasureOnCompacts ζ] [ζ.IsMulLeftInvariant]
      (h : ζ = μ.prod ν) : ζ.haarScalarFactor (μ.prod ν) = 1 := by
    subst ζ
    exact Measure.haarScalarFactor_self _
  exact heq _ (map_mul_right_eq_self (μ.prod ν) q)

/-- The modular character on the original matrix Levi section is the
absolute determinant of its action on the rectangular unipotent radical.

Blueprint: unitary_shimura.type_a_two_block_parabolic_modular
-/
theorem modularCharacter_typeATwoBlockLeviSection (e : J ≃ A ⊕ D)
    (a : GL A ℝ) (d : GL D ℝ) :
    let m := typeATwoBlockWeights e
    let s : L[m] →* P[m] := Subgroup.inclusion (show L[m] ≤ P[m] from inf_le_left)
    (Measure.modularCharacter (s (typeATwoBlockLeviMulEquiv e (a,d))) : ℝ) =
      |a.val.det ^ Fintype.card D * d.inv.det ^ Fintype.card A| := by
  intro m s
  borelize U Q (↥P[m])
  let N := (typeAParabolicLeviRetraction m).ker
  let i : U →* P[m] := N.subtype.comp (typeATwoBlockParabolicRadicalEquiv e).toMulEquiv.toMonoidHom
  let s' : Q →* P[m] := s.comp (typeATwoBlockLeviMulEquiv e).toMonoidHom
  let E : U × Q ≃ₜ P[m] :=
    ((typeATwoBlockParabolicRadicalEquiv e).toHomeomorph.prodCongr
      (typeATwoBlockLeviHomeomorph e)).trans (typeAParabolicSplitHomeomorph m)
  have hE (X : U) (q : Q) : E (X,q) = i X * s' q :=
    typeAParabolicSplitHomeomorph_apply m (typeATwoBlockParabolicRadicalEquiv e X)
      (typeATwoBlockLeviMulEquiv e q)
  let F (q : Q) := linearEquivToContinuousMulEquiv
    (typeATwoBlockRadicalLinearEquiv q.1 q.2)
  have hF (q : Q) (X : U) : s' q * i X = i (F q X) * s' q :=
    typeATwoBlockRadicalLinearEquiv_mul e q.1 q.2 X
  have h := modularCharacter_eq_haarChar_mul_of_split i s' E hE F hF (a,d)
  rw [modularCharacter_typeAGeneralLinear_prod_eq_one, mul_one] at h
  change (Measure.modularCharacter (s' (a,d)) : ℝ) = _
  rw [h]
  have hdet := mulEquivHaarChar_linearEquiv (typeATwoBlockRadicalLinearEquiv a d)
  rw [det_typeATwoBlockRadicalLinearEquiv] at hdet
  exact (congrArg ENNReal.toReal hdet).trans (ENNReal.toReal_ofReal (abs_nonneg _))

/-- The parabolic normalizing character on the original section is the
positive square root of the absolute block determinant.

Blueprint: unitary_shimura.type_a_two_block_parabolic_modular
-/
theorem halfModularCharacter_typeATwoBlockLeviSection (e : J ≃ A ⊕ D)
    (a : GL A ℝ) (d : GL D ℝ) :
    let m := typeATwoBlockWeights e
    let s : L[m] →* P[m] := Subgroup.inclusion (show L[m] ≤ P[m] from inf_le_left)
    ((halfModularCharacter (s (typeATwoBlockLeviMulEquiv e (a,d))) : ℂˣ) : ℂ) =
      (Real.sqrt |a.val.det ^ Fintype.card D * d.inv.det ^ Fintype.card A| : ℂ) := by
  intro m s
  rw [halfModularCharacter_coe, modularCharacter_typeATwoBlockLeviSection e a d]

/-- The modular character is trivial on the original rectangular kernel.

Blueprint: unitary_shimura.type_a_two_block_parabolic_modular
-/
theorem modularCharacter_typeATwoBlockRadical_eq_one (e : J ≃ A ⊕ D)
    (x : (typeAParabolicLeviRetraction (typeATwoBlockWeights e)).ker) :
    Measure.modularCharacter x.val = 1 := by
  let m := typeATwoBlockWeights e
  let s : L[m] →* P[m] := Subgroup.inclusion (show L[m] ≤ P[m] from inf_le_left)
  let F := typeATwoBlockParabolicRadicalEquiv e
  obtain ⟨X, rfl⟩ := F.surjective x
  let a : GL A ℝ := ⟨-1, -1, by simp, by simp⟩
  let l := s (typeATwoBlockLeviMulEquiv e (a, (1 : GL D ℝ)))
  have hX : Multiplicative.ofAdd (typeATwoBlockRadicalLinearEquiv a 1 X.toAdd) = X⁻¹ := by
    apply Multiplicative.toAdd.injective
    change (-1 : Matrix A A ℝ) * X.toAdd * (1 : Matrix D D ℝ) = -X.toAdd
    simp
  have h := typeATwoBlockRadicalLinearEquiv_mul e a 1 X
  change l * (F X).val = (F (Multiplicative.ofAdd
    (typeATwoBlockRadicalLinearEquiv a 1 X.toAdd))).val * l at h
  rw [hX, map_inv] at h
  apply modularCharacter_eq_one_of_conjugate_inv (F X).val l
  change l * (F X).val * l⁻¹ = (F X).val⁻¹
  rw [h, mul_inv_cancel_right]
  rfl

/-- The normalizing character on the original parabolic is the
exponential of the mixed-block logarithmic half-sum.

Blueprint: unitary_shimura.type_a_two_block_parabolic_modular
-/
theorem halfModularCharacter_typeATwoBlockParabolic (e : J ≃ A ⊕ D)
    (g : P[typeATwoBlockWeights e]) :
    let q := (typeATwoBlockLeviMulEquiv e).symm
      (typeAParabolicLeviRetraction (typeATwoBlockWeights e) g)
    ((halfModularCharacter g : ℂˣ) : ℂ) = (Real.exp
      (((Fintype.card D : ℝ) * Real.log q.1.val.det -
        (Fintype.card A : ℝ) * Real.log q.2.val.det) / 2) : ℂ) := by
  intro q
  let m := typeATwoBlockWeights e
  let r := typeAParabolicLeviRetraction m
  let s : L[m] →* P[m] := Subgroup.inclusion (show L[m] ≤ P[m] from inf_le_left)
  let E := typeAParabolicSplitHomeomorph m
  obtain ⟨⟨u, l⟩, h⟩ := E.surjective g
  have hg : g = u.val * s l := h.symm.trans (typeAParabolicSplitHomeomorph_apply m u l)
  have hl : r g = l := by
    rw [hg, map_mul, show r u.val = 1 from u.property, one_mul]
    exact DFunLike.congr_fun (typeAParabolicLeviRetraction_comp_inclusion m) l
  have hq : typeATwoBlockLeviMulEquiv e q = l := by
    change typeATwoBlockLeviMulEquiv e ((typeATwoBlockLeviMulEquiv e).symm (r g)) = l
    rw [MulEquiv.apply_symm_apply, hl]
  have hmod : Measure.modularCharacter g = Measure.modularCharacter (s l) := by
    rw [hg, map_mul, modularCharacter_typeATwoBlockRadical_eq_one e u, one_mul]
  rw [halfModularCharacter_coe, hmod, ← hq, modularCharacter_typeATwoBlockLeviSection e q.1 q.2]
  congr 1
  have ha := q.1.det_ne_zero
  have hd : q.2.inv.det ≠ 0 := (q.2⁻¹).det_ne_zero
  have hdi : q.2.inv.det = q.2.val.det⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← Matrix.det_mul, Units.inv_val, Matrix.det_one]
  have hpos : 0 < |q.1.val.det ^ Fintype.card D * q.2.inv.det ^ Fintype.card A| :=
    abs_pos.mpr (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hd))
  rw [← Real.exp_log (Real.sqrt_pos.2 hpos), Real.log_sqrt hpos.le, Real.log_abs,
    Real.log_mul (pow_ne_zero _ ha) (pow_ne_zero _ hd), Real.log_pow, Real.log_pow,
    hdi, Real.log_inv]
  apply congrArg Real.exp
  ring

end Langlands.RealCoveringGroups
