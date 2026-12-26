import LanglandsLean.AlgebraicGeometry.RealPointsLinearRepresentation
import LanglandsLean.AlgebraicGroups.Tori.SplitTorusRealPoints
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointComparison
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! # Extending a diagonal realization from real squares of a split torus -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme TauCeti
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ

variable {T : Grp (Over (Spec R))}

attribute [local instance] Langlands.AlgebraicGeometry.originalCompactComponentsOver
local instance splitTorusMatrixGrp : GrpObj (T.X.left.asOver (Spec R)) := T.grp

/-- The matrix realization of real points of the bundled group. -/
abbrev subgroupRealMatrixHom {G : Grp (Over (Spec R))} {n : ℕ}
    (f : G ⟶ GeneralLinear.groupScheme ℝ n) : (specOver ℝ ℝ ⟶ G.X) →* (Matrix (Fin n) (Fin n) ℝ)ˣ :=
  generalLinearRealPointHom G.X.left n f

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
/-- An algebraic matrix representation of the original split torus has a
basis of real vectors of algebraic character weight.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem exists_splitTorus_matrix_weight_basis
    (hT : IsSplitTorus ℝ T) {d : ℕ} (f : T ⟶ GeneralLinear.groupScheme ℝ d) :
    ∃ (b : Module.Basis (Fin d) ℝ (Fin d → ℝ)) (χ : Fin d → CharacterGroup R T),
      ∀ (p : specOver ℝ ℝ ⟶ T.X) i,
        (GeneralLinear.schemePointsMulEquiv d ℝ (p ≫ f.hom.hom) : Matrix (Fin d) (Fin d) ℝ)
          *ᵥ b i = realPointsEvaluation T.X.left p (characterCoordinate R (χ i)) • b i := by
  classical
  let V := Fin d → ℝ
  let M := Matrix (Fin d) (Fin d) ℝ
  let g : (specOver ℝ ℝ ⟶ T.X) →* Mˣ := generalLinearRealPointHom T.X.left d f
  let m : M ≃ₐ[ℝ] Module.End ℝ V := Matrix.toLinAlgEquiv'
  let r := m.toMonoidHom.comp ((Units.coeHom M).comp g)
  let b₀ := Pi.basisFun ℝ (Fin d)
  let : Algebra ℝ Γ(T.X.left, ⊤) := AlgHomPointsPresheaf.gammaAlgebra R T.X
  have hentry (i j : Fin d) :
      ∃ a : Γ(T.X.left, ⊤), ∀ p : specOver ℝ ℝ ⟶ T.X,
        pointAlgHom T.X.left p a = (g p : M) i j := by
    obtain ⟨a, ha⟩ := exists_evaluation_generalLinearPointHom_entry T.X.left d f i j
    exact ⟨a, fun p ↦ ha ℝ p⟩
  choose a ha using hentry
  have hreg (x : V) (ℓ : V →ₗ[ℝ] ℝ) :
      ∃ z : Γ(T.X.left, ⊤), ∀ p : specOver ℝ ℝ ⟶ T.X,
        realPointsEvaluation T.X.left p z = ℓ (r p x) := by
    refine ⟨∑ i, ∑ j, (x j * ℓ (b₀ i)) • a i j, fun p ↦ ?_⟩
    change pointAlgHom T.X.left p _ = ℓ ((g p : M) *ᵥ x)
    rw [map_sum]
    calc
      _ = ∑ i, ∑ j, (g p : M) i j * x j * ℓ (b₀ i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_smul, ha]
        simp only [smul_eq_mul]
        ring
      _ = ∑ i, ((g p : M) *ᵥ x) i * ℓ (b₀ i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
      _ = ℓ (∑ i, (((g p : M) *ᵥ x) i) • b₀ i) := by
        simp only [map_sum, map_smul, smul_eq_mul]
      _ = _ := congrArg ℓ (b₀.sum_repr ((g p : M) *ᵥ x))
  let W : Set V := {v | ∃ χ : CharacterGroup R T, ∀ p,
    r p v = realPointsEvaluation T.X.left p (characterCoordinate R χ) • v}
  have hspan : Submodule.span ℝ W = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨n, χ, v, hx, hv⟩ := exists_character_weight_sum T hT r x (hreg x)
    rw [hx]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨χ i, hv i⟩
  have hdim : Module.finrank ℝ (Submodule.span ℝ W) = d := by
    rw [hspan, finrank_top]
    exact (Module.finrank_eq_card_basis b₀).trans (Fintype.card_fin d)
  obtain ⟨v, hv, hvs, hvi⟩ := hdim ▸ Submodule.exists_fun_fin_finrank_span_eq ℝ W
  choose χ hχ using hv
  let b := Module.Basis.mk hvi (hvs.trans hspan).ge
  refine ⟨b, χ, fun p i ↦ ?_⟩
  have hi : b i = v i := by simp [b]
  rw [hi]
  exact hχ i p

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- If the square real points of a split torus are diagonal in an algebraic
matrix representation, all points over a commutative real algebra are
diagonal in that representation.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem diagonal_splitTorus_points_of_diagonal_squares
    (hT : IsSplitTorus ℝ T) {d : ℕ} (f : T ⟶ GeneralLinear.groupScheme ℝ d)
    (h : ∀ (p : specOver ℝ ℝ ⟶ T.X) (i j : Fin d), i ≠ j →
      GeneralLinear.schemePointsMulEquiv d ℝ ((p ^ 2) ≫ f.hom.hom) i j = 0)
    {B : Type} [CommRing B] [Algebra ℝ B] (q : specOver ℝ B ⟶ T.X) :
    ∃ w : Fin d → B,
      (GeneralLinear.schemePointsMulEquiv d B (q ≫ f.hom.hom) : Matrix (Fin d) (Fin d) B) =
        Matrix.diagonal w := by
  let ρ := GeneralLinear.schemePointsMulEquiv d B (q ≫ f.hom.hom)
  refine ⟨fun i ↦ ρ i i, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [ρ, Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hij]
    obtain ⟨b, hb⟩ := exists_evaluation_generalLinearPointHom_entry T.X.left d f i j
    have hz : b = 0 := regular_eq_zero_of_eval_squareRealPoints T hT _ (by
      intro p
      exact (hb ℝ (p ^ 2)).trans (h p i j hij))
    have he := hb B q
    rw [hz, map_zero] at he
    exact he.symm

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- A faithful closed matrix representation can be expressed in a real
basis in which the given split torus is diagonal over every real algebra.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem exists_closedImmersion_diagonal_on_splitTorus
    {G : Grp (Over (Spec R))} (hT : IsSplitTorus ℝ T) (j : T ⟶ G)
    {d : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ d) [IsClosedImmersion f.hom.hom.left] :
    ∃ f' : G ⟶ GeneralLinear.groupScheme ℝ d, IsClosedImmersion f'.hom.hom.left ∧
      ∀ (B : Type) [CommRing B] [Algebra ℝ B] (p : specOver ℝ B ⟶ T.X),
        ∃ a : Fin d → B,
          (GeneralLinear.schemePointsMulEquiv d B (p ≫ j.hom.hom ≫ f'.hom.hom) :
            Matrix (Fin d) (Fin d) B) = Matrix.diagonal a := by
  classical
  let GLR := GeneralLinear.groupScheme ℝ d
  let M := Matrix (Fin d) (Fin d) ℝ
  obtain ⟨b, χ, hb⟩ := exists_splitTorus_matrix_weight_basis hT (j ≫ f)
  let b₀ := Pi.basisFun ℝ (Fin d)
  let Q : Mˣ := ⟨b.toMatrix b₀, b₀.toMatrix b,
    b.toMatrix_mul_toMatrix_flip b₀, b₀.toMatrix_mul_toMatrix_flip b⟩
  let eR : (specOver ℝ ℝ ⟶ GLR.X) ≃* Mˣ := GeneralLinear.schemePointsMulEquiv d ℝ
  let q : specOver ℝ ℝ ⟶ GLR.X := eR.symm Q
  let e : GLR ≅ GLR := conjugationIsoByRealPoint GLR.X.left q
  let f' := f ≫ e.hom
  have hclosed : IsClosedImmersion f'.hom.hom.left := by
    let : IsIso e.hom.hom.hom.left := inferInstanceAs
      (IsIso (((Grp.forget (Over (Spec R))) ⋙ Over.forget (Spec R)).map e.hom))
    change IsClosedImmersion (f.hom.hom.left ≫ e.hom.hom.hom.left)
    infer_instance
  have hreal (p : specOver ℝ ℝ ⟶ T.X) :
      (eR (p ≫ (j ≫ f').hom.hom) : M) =
        Matrix.diagonal (fun i ↦ realPointsEvaluation T.X.left p (characterCoordinate R (χ i))) := by
    let A : M := eR (p ≫ (j ≫ f).hom.hom)
    have he : eR (p ≫ (j ≫ f').hom.hom) = Q * eR (p ≫ (j ≫ f).hom.hom) * Q⁻¹ := by
      have hh : p ≫ (j ≫ f').hom.hom =
          (p ≫ (j ≫ f).hom.hom) ≫ conjugationByRealPoint GLR.X.left q := by
        simp only [f', Grp.comp_hom_hom, Category.assoc]
        rfl
      have hc : (p ≫ (j ≫ f).hom.hom) ≫ conjugationByRealPoint GLR.X.left q =
          q * (p ≫ (j ≫ f).hom.hom) * q⁻¹ :=
        realPoint_comp_conjugationByRealPoint GLR.X.left q (p ≫ (j ≫ f).hom.hom)
      calc
        _ = eR (q * (p ≫ (j ≫ f).hom.hom) * q⁻¹) := congrArg eR (hh.trans hc)
        _ = _ := by
          rw [map_mul, map_mul, map_inv, show eR q = Q from eR.apply_symm_apply Q]
    rw [he]
    let A' := Matrix.toLin b₀ b₀ A
    change b.toMatrix b₀ * A * b₀.toMatrix b = _
    have hv : A'.toMatrix b₀ b₀ = A := LinearMap.toMatrix_toLin b₀ b₀ A
    rw [← hv, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
    ext i k
    rw [LinearMap.toMatrix_apply]
    have hAk : A' (b k) = realPointsEvaluation T.X.left p (characterCoordinate R (χ k)) • b k := by
      change Matrix.toLin (Pi.basisFun ℝ (Fin d)) (Pi.basisFun ℝ (Fin d)) A (b k) = _
      rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply]
      exact hb p k
    rw [hAk, map_smul, Module.Basis.repr_self]
    by_cases hik : i = k
    · subst k
      simp
    · simp [Matrix.diagonal_apply_ne _ hik, Ne.symm hik]
  have hsq (t : specOver ℝ ℝ ⟶ T.X) (i k : Fin d) (hik : i ≠ k) :
      eR ((t ^ 2) ≫ (j ≫ f').hom.hom) i k = 0 := by
    have hh := congrArg (fun A : M ↦ A i k) (hreal (t ^ 2))
    exact hh.trans (Matrix.diagonal_apply_ne _ hik)
  refine ⟨f', hclosed, fun B _ _ p ↦ ?_⟩
  simpa only [Grp.comp_hom_hom, Category.assoc] using
    diagonal_splitTorus_points_of_diagonal_squares hT (j ≫ f') hsq p

open scoped Matrix.Norms.Operator in
/-- A real matrix is diagonal if its whole exponential line is diagonal. -/
theorem matrix_eq_diagonal_of_exp_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (h : ∀ t : ℝ, ∃ v, NormedSpace.exp (t • A) = Matrix.diagonal v) :
    A = Matrix.diagonal (fun i ↦ A i i) := by
  let M := Matrix (Fin d) (Fin d) ℝ
  let : NormedRing M := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℝ M := Matrix.linftyOpNormedAlgebra
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  ext i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hij]
    let L : M →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
    have hderiv := hasDerivAt_exp_smul_const A (0 : ℝ)
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at hderiv
    have hd := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hderiv
    have hz : (fun t : ℝ ↦ L (NormedSpace.exp (t • A))) = fun _ ↦ (0 : ℝ) := by
      funext t
      obtain ⟨v, hv⟩ := h t
      change (NormedSpace.exp (t • A)) i j = 0
      rw [hv, Matrix.diagonal_apply_ne _ hij]
    have he : deriv (fun t : ℝ ↦ L (NormedSpace.exp (t • A))) 0 = A i j := hd.deriv
    rw [hz, deriv_const] at he
    exact he.symm

/-- For an invertible matrix, a single permutation describes its conjugation
on every diagonal matrix whose conjugate is again diagonal. The permutation
need not be unique when some of the diagonal characters coincide.
Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem exists_perm_of_conjugates_diagonal {k Idx : Type*} [Field k]
    [Fintype Idx] [DecidableEq Idx] (g : (Matrix Idx Idx k)ˣ) :
    ∃ σ : Equiv.Perm Idx, ∀ x y : Idx → k,
      (g : Matrix Idx Idx k) * Matrix.diagonal x * (↑g⁻¹ : Matrix Idx Idx k) =
        Matrix.diagonal y → ∀ i, y (σ i) = x i := by
  classical
  have hd := (Matrix.isUnits_det_units g).ne_zero
  rw [Matrix.det_apply'] at hd
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hp (i : Idx) : (g : Matrix Idx Idx k) (σ i) i ≠ 0 := by
    intro hi
    apply hσ
    rw [Finset.prod_eq_zero (f := fun j : Idx ↦ (g : Matrix Idx Idx k) (σ j) j)
      (Finset.mem_univ i) hi, mul_zero]
  refine ⟨σ, fun x y h i ↦ ?_⟩
  have hm : (g : Matrix Idx Idx k) * Matrix.diagonal x = Matrix.diagonal y * (g : Matrix Idx Idx k) := by
    rw [← h, mul_assoc (_ * _), Units.inv_mul, mul_one]
  have he := congrArg (fun A : Matrix Idx Idx k ↦ A (σ i) i) hm
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
  exact (mul_left_cancel₀ (hp i) (he.trans (mul_comm _ _))).symm

end Langlands.RealCoveringGroups
