import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedMatrixRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedTorus
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicTorusRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicNormalizerQuotient
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealLieSimplicity
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Linarith
import LanglandsLean.AlgebraicGroups.Tori.SplitTorusSmooth

/-!
# Diagonal exponentials and geometric maximality of a split torus

## Knowledge base

The geometric prerequisites of Proposition 5.2.
-/

section

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme TauCeti
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "CC" => CommRingCat.of ℂ
local notation "S" => Spec RR
local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))

set_option backward.isDefEq.respectTransparency false in
/-- The faithful complexified matrix realization takes the original
points over the complex field to their original matrices. -/
theorem complexifiedMatrixRepresentation_apply_complexPoint
    {G : Grp (Over S)} {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n)
    (p : specOver ℝ ℂ ⟶ G.X) :
    GeneralLinear.schemePointsMulEquiv n ℂ
      (pointOfComplexification G.X p ≫ (complexifiedMatrixRepresentation f).hom.hom) =
      GeneralLinear.schemePointsMulEquiv n ℂ (p ≫ f.hom.hom) := by
  change GeneralLinear.schemePointsMulEquiv n ℂ
    (pointOfComplexification G.X p ≫ ((Over.pullback b).map f.hom.hom) ≫
      (generalLinearComplexification n).hom.hom.hom) = _
  rw [← Category.assoc, pointOfComplexification_natural, schemePointsMulEquiv_complexification]

set_option backward.isDefEq.respectTransparency false in
/-- Conjugating the faithful complexified matrix realization by a complex
change of basis gives the corresponding matrix conjugation on every
point over the complex field. -/
theorem exists_closedImmersion_complexifiedMatrixRepresentation_conj_on_complexPoints
    {G : Grp (Over S)} {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n)
    [IsClosedImmersion f.hom.hom.left] (u : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    ∃ i : ((Over.pullback b).mapGrp.obj G) ⟶ GeneralLinear.groupScheme ℂ n,
      IsClosedImmersion i.hom.hom.left ∧
      ∀ p : specOver ℝ ℂ ⟶ G.X,
        GeneralLinear.schemePointsMulEquiv n ℂ (pointOfComplexification G.X p ≫ i.hom.hom) =
          u * GeneralLinear.schemePointsMulEquiv n ℂ (p ≫ f.hom.hom) * u⁻¹ := by
  let e := (generalLinearConjugation n u).hom
  let i := complexifiedMatrixRepresentation f ≫ e
  refine ⟨i, ?_, fun p ↦ ?_⟩
  · let : IsClosedImmersion (complexifiedMatrixRepresentation f).hom.hom.left :=
      isClosedImmersion_complexifiedMatrixRepresentation f
    let : IsIso e.hom.hom.left := inferInstanceAs
      (IsIso (((Grp.forget (Over (Spec CC))) ⋙ Over.forget (Spec CC)).map e))
    change IsClosedImmersion ((complexifiedMatrixRepresentation f).hom.hom.left ≫ e.hom.hom.left)
    infer_instance
  · change GeneralLinear.schemePointsMulEquiv n ℂ
      ((pointOfComplexification G.X p ≫ (complexifiedMatrixRepresentation f).hom.hom) ≫ e.hom.hom) = _
    rw [schemePointsMulEquiv_generalLinearConjugation, complexifiedMatrixRepresentation_apply_complexPoint]

end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme
open Langlands.AlgebraicGeometry

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "C" => CommRingCat.of ℂ
local notation "S" => Spec R
local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))

set_option backward.isDefEq.respectTransparency false in
/-- A point of the original real group over the complex field factors
through the original subgroup if the corresponding point of the
complexification factors through the complexified subgroup. -/
theorem exists_complexPoint_factor_of_baseChangeSubgroup_mem
    (G : Grp (Over S)) (T : Subobject G) (p : specOver ℝ ℂ ⟶ G.X)
    (hp : pointOfComplexification G.X p ∈ subgroupSchemePoints
      ((Over.pullback b).mapGrp.obj G) (baseChangeSubgroup b G T) (specOver ℂ ℂ)) :
    ∃ q : specOver ℝ ℂ ⟶ (T : Grp (Over S)).X, q ≫ T.arrow.hom.hom = p := by
  let A := (T : Grp (Over S))
  let i := T.arrow.hom.hom
  let Q := baseChangeSubgroup b G T
  let e := baseChangeSubgroupIso b G T
  obtain ⟨q, hq⟩ := (mem_subgroupSchemePoints_iff _ Q _ _).mp hp
  let qc := q ≫ e.hom.hom.hom
  have he : e.hom ≫ ((Over.pullback b).mapGrp).map T.arrow = Q.arrow := by
    let : Mono T.arrow.hom.hom := inferInstanceAs (Mono ((Grp.forget _).map T.arrow))
    let : Mono ((Over.pullback b).map T.arrow.hom.hom) := inferInstance
    let : Mono (((Over.pullback b).mapGrp).map T.arrow) :=
      (Grp.forget _).mono_of_mono_map
        (inferInstanceAs (Mono ((Over.pullback b).map T.arrow.hom.hom)))
    dsimp only [e, Q]
    unfold baseChangeSubgroupIso baseChangeSubgroup
    exact Subobject.underlyingIso_hom_comp_eq_mk _
  have hq' : qc ≫ (Over.pullback b).map i = pointOfComplexification G.X p := by
    change q ≫ e.hom.hom.hom ≫ (((Over.pullback b).mapGrp).map T.arrow).hom.hom = _
    rw [← Grp.comp_hom_hom, he]
    exact hq
  have hone : (specOver ℂ ℂ).hom = 𝟙 (Spec C) := by
    change Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) = _
    rw [show algebraMap ℂ ℂ = RingHom.id ℂ from rfl, CommRingCat.ofHom_id, Spec.map_id]
  have hw : (qc.left ≫ pullback.fst A.X.hom b) ≫ A.X.hom = (specOver ℝ ℂ).hom := by
    have hqc : qc.left ≫ pullback.snd A.X.hom b = 𝟙 _ := qc.w.trans hone
    rw [Category.assoc, pullback.condition, ← Category.assoc, hqc, Category.id_comp]
    rfl
  let z : specOver ℝ ℂ ⟶ A.X := Over.homMk (qc.left ≫ pullback.fst A.X.hom b) hw
  refine ⟨z, Over.OverMorphism.ext ?_⟩
  have h := congrArg (fun v : specOver ℂ ℂ ⟶ (Over.pullback b).obj G.X ↦
    v.left ≫ pullback.fst G.X.hom b) hq'
  rw [pointOfComplexification_fst] at h
  simp only [Over.comp_left, Category.assoc, Over.pullback_map_left, pullback.lift_fst] at h
  exact h

end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicitySmooth originalRealLieSimplicityTopology originalRealLieSimplicityCharts
  originalRealLieSimplicityLieGroup originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityFinite

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- If the real exponential line of a real matrix belongs to the
complexified matrix realization of a split torus, each point on that
line is the exponential of a matrix in the real differential image. -/
theorem exists_matrixExp_eq_splitTorus_matrixDifferential_exp
    (T : Grp (Over S)) [IsAffine T.X.left] [Smooth T.X.hom]
    (hT : IsSplitTorus ℝ T) {n : ℕ} (f : T ⟶ GeneralLinear.groupScheme ℝ n)
    [IsClosedImmersion f.hom.hom.left]
    (hf : ContMDiff (Chart T) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞
      (show (pt ⟶ T.X) →* (Matrix (Fin n) (Fin n) ℝ)ˣ from generalLinearRealPointHom T.X.left n f))
    (X : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ t : ℝ, ∃ p : specOver ℝ ℂ ⟶ T.X,
      (GeneralLinear.schemePointsMulEquiv n ℂ (p ≫ f.hom.hom) : Matrix (Fin n) (Fin n) ℂ) =
        NormedSpace.exp ((t : ℂ) • (algebraMap ℝ ℂ).mapMatrix X)) :
    let M := Matrix (Fin n) (Fin n) ℝ
    let d := (LieGroups.unitsLieAlgebraEquiv (A := M)).toLieHom.comp
      (LieGroups.homLieHom (show (pt ⟶ T.X) →* Mˣ from generalLinearRealPointHom T.X.left n f) hf)
    ∀ t : ℝ, ∃ v : Tangent T, NormedSpace.exp (t • X) = NormedSpace.exp (d v) := by
  let M := Matrix (Fin n) (Fin n) ℝ
  let A := GeneralLinear.groupScheme ℝ n
  let r : (pt ⟶ T.X) →* Mˣ := generalLinearRealPointHom T.X.left n f
  let d := (LieGroups.unitsLieAlgebraEquiv (A := M)).toLieHom.comp (LieGroups.homLieHom r hf)
  let e := GeneralLinear.schemePointsMulEquiv (R := ℝ) n ℝ
  let : IsAffine A.X.left := by
    change IsAffine (GeneralLinear.groupScheme ℝ n).X.left
    rw [GeneralLinear.groupScheme_X_left]
    infer_instance
  let a := Algebra.ofId ℝ ℂ
  let m := a.mapMatrix (m := Fin n)
  let : NormedAlgebra ℚ M := NormedAlgebra.restrictScalars ℚ ℝ M
  let : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hm : Continuous m := (LinearMap.toContinuousLinearMap m.toLinearMap).continuous
  change ∀ t : ℝ, ∃ v : Tangent T, NormedSpace.exp (t • X) = NormedSpace.exp (d v)
  intro t
  let u : Mˣ :=
    { val := NormedSpace.exp ((t / 2) • X)
      inv := NormedSpace.exp (-((t / 2) • X))
      val_inv := by
        calc
          _ = NormedSpace.exp ((t / 2) • X + -((t / 2) • X)) :=
            (NormedSpace.exp_add_of_commute (Commute.refl ((t / 2) • X)).neg_right).symm
          _ = _ := by rw [add_neg_cancel, NormedSpace.exp_zero]
      inv_val := by
        calc
          _ = NormedSpace.exp (-((t / 2) • X) + (t / 2) • X) :=
            (NormedSpace.exp_add_of_commute (Commute.refl ((t / 2) • X)).neg_left).symm
          _ = _ := by rw [neg_add_cancel, NormedSpace.exp_zero] }
  let x : pt ⟶ A.X := e.symm u
  obtain ⟨p, hp⟩ := h (t / 2)
  have hpx : p ≫ f.hom.hom = specOverHom ℝ a ≫ x := by
    apply (GeneralLinear.schemePointsMulEquiv n ℂ).injective
    apply Units.ext
    rw [hp]
    have he := congrArg Units.val (GeneralLinear.schemePointsMulEquiv_mapValue n ℝ a x)
    change (GeneralLinear.schemePointsMulEquiv n ℂ (specOverHom ℝ a ≫ x) : Matrix (Fin n) (Fin n) ℂ) =
      m (e x : M) at he
    rw [he, show e x = u from e.apply_symm_apply u]
    change _ = m (NormedSpace.exp ((t / 2) • X))
    rw [NormedSpace.map_exp m hm, map_smul]
    congr 1
  obtain ⟨q, hq⟩ := exists_realPoint_factor_of_complexPoint_factor f x p hpx
  have hrq : r q = u := by
    change e (q ≫ f.hom.hom) = u
    rw [hq]
    exact e.apply_symm_apply u
  let : Smooth (T.X.left ↘ S) := by change Smooth T.X.hom; infer_instance
  obtain ⟨v, hv⟩ := square_eq_torus_lieGroupExp hT q
  refine ⟨v, ?_⟩
  have hv' := congrArg (fun p ↦ (r p : M)) hv
  rw [map_pow, hrq, lieGroupExp_naturality r hf, units_val_lieGroupExp] at hv'
  change NormedSpace.exp ((t / 2) • X) ^ 2 = NormedSpace.exp (d v) at hv'
  rw [← hv', pow_two, ← NormedSpace.exp_add_of_commute (Commute.refl ((t / 2) • X)),
    ← add_smul, show t / 2 + t / 2 = t by ring]

end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open scoped Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

private theorem exp_smul_conj_diagonal (P : Mˣ) (ν : Fin n → ℂ) (t : ℂ) :
    NormedSpace.exp (t • ((P : M) * Matrix.diagonal ν * ((P⁻¹ : Mˣ) : M))) =
      (P : M) * Matrix.diagonal (fun i ↦ Complex.exp (t * ν i)) * ((P⁻¹ : Mˣ) : M) := by
  rw [← Matrix.smul_mul t ((P : M) * Matrix.diagonal ν) ((P⁻¹ : Mˣ) : M),
    ← Matrix.mul_smul (P : M) t (Matrix.diagonal ν), Matrix.exp_units_conj,
    ← Matrix.diagonal_smul, Matrix.exp_diagonal, Pi.exp_def]
  simp [Complex.exp_eq_exp_ℂ]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Let a complex matrix and a real linear family of matrices be
diagonalized by one basis, with real eigenvalues for the family.
If the real exponential line of the first matrix is contained
in the exponentials of the family, the matrix belongs to the family. -/
theorem mem_range_of_jointDiagonal_exponential_line
    {A : Type*} [AddCommGroup A] [Module ℝ A] (D : A →ₗ[ℝ] M)
    (S : M) (P : Mˣ) (ν : Fin n → ℂ) (w : A → Fin n → ℝ)
    (hS : S = (P : M) * Matrix.diagonal ν * ((P⁻¹ : Mˣ) : M))
    (hD : ∀ X : A, D X = (P : M) * Matrix.diagonal (fun i ↦ (w X i : ℂ)) * ((P⁻¹ : Mˣ) : M))
    (h : ∀ t : ℝ, ∃ X : A, NormedSpace.exp ((t : ℂ) • S) = NormedSpace.exp (D X)) :
    S ∈ D.range := by
  let d := ∑ i, |(ν i).im|
  have hd : 0 ≤ d := Finset.sum_nonneg fun i _ ↦ abs_nonneg (ν i).im
  let t := Real.pi / (d + 1)
  have ht : 0 < t := div_pos Real.pi_pos (by linarith)
  have hsmall (i : Fin n) : |t * (ν i).im| < Real.pi := by
    rw [abs_mul, abs_of_pos ht]
    have hi : |(ν i).im| ≤ d :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (ν j).im) (Finset.mem_univ i)
    calc
      t * |(ν i).im| ≤ t * d := mul_le_mul_of_nonneg_left hi ht.le
      _ < Real.pi := by
        change Real.pi / (d + 1) * d < Real.pi
        rw [div_mul_eq_mul_div]
        exact (div_lt_iff₀ (by linarith)).mpr (by linarith [Real.pi_pos])
  obtain ⟨X, hX⟩ := h t
  have hdiag : Matrix.diagonal (fun i ↦ Complex.exp ((t : ℂ) * ν i)) =
      Matrix.diagonal (fun i ↦ Complex.exp (w X i : ℂ)) := by
    rw [hS, hD X, exp_smul_conj_diagonal, ← one_smul ℂ
      ((P : M) * Matrix.diagonal (fun i ↦ (w X i : ℂ)) * ((P⁻¹ : Mˣ) : M)),
      exp_smul_conj_diagonal] at hX
    simp only [one_mul] at hX
    exact (Units.mul_right_inj P).mp ((Units.mul_left_inj P⁻¹).mp hX)
  have hv (i : Fin n) : (t : ℂ) * ν i = (w X i : ℂ) := by
    have he : Complex.exp ((t : ℂ) * ν i) = Complex.exp (w X i : ℂ) := by
      simpa only [Matrix.diagonal_apply_eq] using congrArg (fun A : M ↦ A i i) hdiag
    have him : ((t : ℂ) * ν i).im = t * (ν i).im := by simp [Complex.mul_im]
    have hi := abs_lt.mp (hsmall i)
    apply Complex.exp_inj_of_neg_pi_lt_of_le_pi (by rw [him]; exact hi.1)
      (by rw [him]; exact hi.2.le) _ _ he
    · simpa only [Complex.ofReal_im] using neg_lt_zero.mpr Real.pi_pos
    · simpa only [Complex.ofReal_im] using Real.pi_pos.le
  have heq : (t : ℂ) • S = D X := by
    rw [hS, hD X, ← Matrix.smul_mul (t : ℂ) ((P : M) * Matrix.diagonal ν) ((P⁻¹ : Mˣ) : M),
      ← Matrix.mul_smul (P : M) (t : ℂ) (Matrix.diagonal ν), ← Matrix.diagonal_smul]
    rw [show (t : ℂ) • ν = (fun i ↦ (w X i : ℂ)) from funext hv]
  refine ⟨t⁻¹ • X, ?_⟩
  change t • S = D X at heq
  rw [map_smul, ← heq, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "CC" => CommRingCat.of ℂ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "pc" => specOver ℝ ℂ
local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicitySmooth originalRealLieSimplicityTopology originalRealLieSimplicityCharts
  originalRealLieSimplicityLieGroup originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityFinite

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance semisimpleExponentialAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3400000 in
/-- A real matrix commuting with the differential of the split maximal
torus belongs to that differential image if it is jointly diagonalized
with that image and its exponential line belongs to the complex group. -/
theorem mem_matrixDifferential_range_of_jointDiagonal_complexExp
    (G : Grp (Over S)) [IsAffine G.X.left] (T : Subobject G)
    (hT : IsGeometricMaximalTorus ℝ ℂ G T)
    (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n)
    [IsClosedImmersion f.hom.hom.left] (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : ∀ t : ℝ, ∃ p : pc ⟶ G.X,
      (GeneralLinear.schemePointsMulEquiv n ℂ (p ≫ f.hom.hom) : Matrix (Fin n) (Fin n) ℂ) =
        NormedSpace.exp ((t : ℂ) • (algebraMap ℝ ℂ).mapMatrix X)) :
    let A := (T : Grp (Over S))
    letI : IsClosedImmersion T.arrow.hom.hom.left := hT.1
    letI : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    letI : Smooth A.X.hom := hSplit.smooth
    let M := Matrix (Fin n) (Fin n) ℝ
    let V := Matrix (Fin n) (Fin n) ℂ
    let r : (pt ⟶ A.X) →* Mˣ := generalLinearRealPointHom A.X.left n (T.arrow ≫ f)
    ∀ (hr : ContMDiff (Chart A) 𝓘(ℝ, M) ∞ r),
    let d := (LieGroups.unitsLieAlgebraEquiv (A := M)).toLieHom.comp (LieGroups.homLieHom r hr)
    let c : M →ₐ[ℝ] V := (Algebra.ofId ℝ ℂ).mapMatrix
    ∀ (P : Vˣ) (ν : Fin n → ℂ) (w : Fin n → Tangent A →ₗ[ℝ] ℝ),
      c X = (P : V) * Matrix.diagonal ν * ((P⁻¹ : Vˣ) : V) →
      (∀ Y : Tangent A, c (d Y) = (P : V) * Matrix.diagonal (fun i ↦ (w i Y : ℂ)) *
        ((P⁻¹ : Vˣ) : V)) →
      X ∈ d.toLinearMap.range := by
  dsimp only
  let A := (T : Grp (Over S))
  let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
  let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : Smooth A.X.hom := hSplit.smooth
  let : IsClosedImmersion (T.arrow ≫ f).hom.hom.left := by
    change IsClosedImmersion (T.arrow.hom.hom.left ≫ f.hom.hom.left)
    infer_instance
  let M := Matrix (Fin n) (Fin n) ℝ
  let V := Matrix (Fin n) (Fin n) ℂ
  let r : (pt ⟶ A.X) →* Mˣ := generalLinearRealPointHom A.X.left n (T.arrow ≫ f)
  intro hr P ν w hdiagX hdiagD
  let d := (LieGroups.unitsLieAlgebraEquiv (A := M)).toLieHom.comp (LieGroups.homLieHom r hr)
  let c : M →ₐ[ℝ] V := (Algebra.ofId ℝ ℂ).mapMatrix
  let : NormedAlgebra ℚ M := NormedAlgebra.restrictScalars ℚ ℝ M
  let : NormedAlgebra ℚ V := NormedAlgebra.restrictScalars ℚ ℝ V
  have hc : Continuous c := (LinearMap.toContinuousLinearMap c.toLinearMap).continuous
  choose p hp using hX
  let rC : (pc ⟶ G.X) →* Vˣ := generalLinearPointHom G.X.left n ℂ f
  have hp₀ : p 0 = 1 := by
    have hm : Mono f.hom.hom := Over.mono_of_mono_left f.hom.hom
    apply (cancel_mono f.hom.hom).mp
    apply (GeneralLinear.schemePointsMulEquiv n ℂ).injective
    apply Units.ext
    rw [hp 0, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, MonObj.one_comp, map_one]
    rfl
  let E := Tangent A × ℝ
  let g (v : E) : pc ⟶ G.X :=
    (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫
      (lieGroupExp (I := Chart A) v.1 : pt ⟶ A.X) ≫ T.arrow.hom.hom) * p v.2
  let gC (v : E) := pointOfComplexification G.X (g v)
  let Q := P⁻¹
  obtain ⟨i, hi, hiPoint⟩ :=
    exists_closedImmersion_complexifiedMatrixRepresentation_conj_on_complexPoints f Q
  let : IsClosedImmersion i.hom.hom.left := hi
  let q (k : Fin n) : E →ₗ[ℝ] ℂ :=
    Complex.ofRealCLM.toLinearMap.comp ((w k).comp (LinearMap.fst ℝ (Tangent A) ℝ)) +
      (LinearMap.snd ℝ (Tangent A) ℝ).smulRight (ν k)
  have hq (k : Fin n) (v : E) : q k v = (w k v.1 : ℂ) + (v.2 : ℂ) * ν k := rfl
  have hdiagD' (Y : Tangent A) :
      (Q : V) * c (d Y) * ((Q⁻¹ : Vˣ) : V) = Matrix.diagonal (fun k ↦ (w k Y : ℂ)) := by
    have hP : ((P⁻¹ : Vˣ) : V) * (P : V) = 1 := Units.inv_mul P
    rw [hdiagD, show Q = P⁻¹ from rfl, inv_inv]
    simp only [mul_assoc]
    rw [hP, mul_one, ← mul_assoc ((P⁻¹ : Vˣ) : V) (P : V), hP, one_mul]
  have hdiagX' : (Q : V) * c X * ((Q⁻¹ : Vˣ) : V) = Matrix.diagonal ν := by
    have hP : ((P⁻¹ : Vˣ) : V) * (P : V) = 1 := Units.inv_mul P
    rw [hdiagX, show Q = P⁻¹ from rfl, inv_inv]
    simp only [mul_assoc]
    rw [hP, mul_one, ← mul_assoc ((P⁻¹ : Vˣ) : V) (P : V), hP, one_mul]
  have hg (v : E) :
      (GeneralLinear.schemePointsMulEquiv n ℂ (gC v ≫ i.hom.hom) : V) =
        Matrix.diagonal (fun k ↦ Complex.exp (q k v)) := by
    let y : pt ⟶ A.X := lieGroupExp (I := Chart A) v.1
    let yc : pc ⟶ G.X := specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ y ≫ T.arrow.hom.hom
    have hR (y : pt ⟶ A.X) :
        (rC (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ y ≫ T.arrow.hom.hom) : V) = c (r y : M) := by
      have he := congrArg Units.val (GeneralLinear.schemePointsMulEquiv_mapValue n ℝ
        (Algebra.ofId ℝ ℂ) (y ≫ (T.arrow ≫ f).hom.hom))
      change (GeneralLinear.schemePointsMulEquiv n ℂ
        (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ (y ≫ (T.arrow ≫ f).hom.hom)) : V) =
          c (r y : M) at he
      change (GeneralLinear.schemePointsMulEquiv n ℂ
        ((specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ y ≫ T.arrow.hom.hom) ≫ f.hom.hom) : V) =
          c (r y : M)
      simpa only [Grp.comp_hom_hom, Category.assoc] using he
    have hExp : (r y : M) = NormedSpace.exp (d v.1) := by
      change (r (lieGroupExp (I := Chart A) v.1) : M) = _
      rw [lieGroupExp_naturality r hr, units_val_lieGroupExp] <;> rfl
    have hExp₁ : (rC yc : V) = NormedSpace.exp (c (d v.1)) := by
      rw [show (rC yc : V) = c (r y : M) from hR y, hExp, NormedSpace.map_exp c hc]
    have hExp₂ : (rC (p v.2) : V) = NormedSpace.exp ((v.2 : ℂ) • c X) := hp v.2
    rw [show gC v = pointOfComplexification G.X (g v) from rfl, hiPoint]
    change ((Q * rC (yc * p v.2) * Q⁻¹ : Vˣ) : V) = _
    rw [map_mul, show Q * (rC yc * rC (p v.2)) * Q⁻¹ =
      (Q * rC yc * Q⁻¹) * (Q * rC (p v.2) * Q⁻¹) by group]
    simp only [Units.val_mul]
    rw [hExp₁, hExp₂, ← Matrix.exp_units_conj Q, ← Matrix.exp_units_conj Q, hdiagD']
    have hdiag₀ :
        (Q : V) * ((v.2 : ℂ) • c X) * ((Q⁻¹ : Vˣ) : V) =
          Matrix.diagonal (fun k ↦ (v.2 : ℂ) * ν k) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, hdiagX', ← Matrix.diagonal_smul]
      rfl
    rw [hdiag₀, Matrix.exp_diagonal, Matrix.exp_diagonal, Pi.exp_def, Pi.exp_def,
      Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    rw [hq, Complex.exp_eq_exp_ℂ, NormedSpace.exp_add_of_commute (Commute.all _ _)]
  have hsq (z : pt ⟶ A.X) : ∃ v : E, squarePointOfComplexifiedTorus G T z ≫
      (baseChangeSubgroup b G T).arrow.hom.hom = gC v := by
    let : Smooth (A.X.left ↘ S) := by change Smooth A.X.hom; infer_instance
    obtain ⟨Y, hY⟩ := square_eq_torus_lieGroupExp hSplit z
    refine ⟨(Y, 0), ?_⟩
    rw [squarePointOfComplexifiedTorus_comp_arrow, hY]
    change pointOfComplexification G.X
      (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ lieGroupExp (I := Chart A) Y ≫ T.arrow.hom.hom) =
        pointOfComplexification G.X
          ((specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ lieGroupExp (I := Chart A) Y ≫ T.arrow.hom.hom) * p 0)
    rw [hp₀, mul_one]
  have hTpoint (t : ℝ) : ∃ s : pc ⟶ A.X, s ≫ T.arrow.hom.hom = p t := by
    have hmem := mem_maximalTorus_of_diagonalExponential _ i _ hT.2 q gC hg
      (squarePointOfComplexifiedTorus G T)
      (regular_eq_zero_of_eval_complexified_squareRealPoints G T hT.1 hSplit) hsq
      (0, t)
    have he : gC (0, t) = pointOfComplexification G.X (p t) := by
      change pointOfComplexification G.X
        ((specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ lieGroupExp (I := Chart A) (0 : Tangent A) ≫
          T.arrow.hom.hom) * p t) = _
      rw [lieGroupExp_zero, MonObj.one_comp, MonObj.comp_one, one_mul]
    exact exists_complexPoint_factor_of_baseChangeSubgroup_mem G T (p t) (he ▸ hmem)
  have hline (t : ℝ) : ∃ z : pc ⟶ A.X,
      (GeneralLinear.schemePointsMulEquiv n ℂ (z ≫ (T.arrow ≫ f).hom.hom) : V) =
        NormedSpace.exp ((t : ℂ) • c X) := by
    obtain ⟨z, hz⟩ := hTpoint t
    refine ⟨z, ?_⟩
    rw [Grp.comp_hom_hom, ← Category.assoc, hz]
    exact hp t
  let D : Tangent A →ₗ[ℝ] V := c.toLinearMap.comp d.toLinearMap
  have he (t : ℝ) : ∃ Y : Tangent A,
      NormedSpace.exp ((t : ℂ) • c X) = NormedSpace.exp (D Y) := by
    obtain ⟨Y, hY⟩ :=
      exists_matrixExp_eq_splitTorus_matrixDifferential_exp A hSplit (T.arrow ≫ f) hr X hline t
    refine ⟨Y, ?_⟩
    have h := congrArg c hY
    rw [NormedSpace.map_exp c hc, NormedSpace.map_exp c hc, map_smul] at h
    change NormedSpace.exp (t • c X) = NormedSpace.exp (c (d Y))
    exact h
  obtain ⟨Y, hY⟩ := mem_range_of_jointDiagonal_exponential_line D (c X) P ν
    (fun Y k ↦ w k Y) hdiagX hdiagD he
  refine ⟨Y, ?_⟩
  change c (d Y) = c X at hY
  change d Y = X
  ext i j
  exact Complex.ofReal_injective (congrArg (fun m : V ↦ m i j) hY)

end Langlands.RealCoveringGroups

end
end

