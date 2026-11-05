import LanglandsLean.AlgebraicGroups.ReductiveGroups.UnipotentRadical
import LanglandsLean.AlgebraicGeometry.RealPointsLinearRepresentation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointComparison
import Mathlib.Algebra.Lie.AdjointAction.Basic
import TauCeti.Algebra.Lie.Basic


/-!
# Matrix coefficients of representations of unipotent groups

The coefficients are taken in the canonical coordinate Hopf algebra of the
original affine group scheme. Evaluation on algebra-valued points agrees
with the matrix of the original representation.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti
open Langlands.AlgebraicGeometry
open scoped TensorProduct BigOperators CategoryTheory.MonObj
namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The regular coefficients of the given matrix representation satisfy the
matrix coproduct and counit identities, and evaluate to the original
matrix entries over every coefficient algebra.

Blueprint: affine_group_schemes.real_points_linear_representation
-/
theorem exists_generalLinear_coefficientMatrix (G : Scheme) [G.Over S]
    [IsAlgebraicGroup G S] {n : ℕ}
    (f : Grp.mk (G.asOver S) ⟶ GeneralLinear.groupScheme ℝ n) :
    let : IsAffine G := isAffine_of_isAffineHom (G ↘ S)
    letI : HopfAlgebra ℝ Γ(G, ⊤) :=
      AlgebraicGeometry.instHopfAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopOfGrpObjOverSchemeSpecAsOverOfIsAffine
        (R := RR) (G := G)
    ∃ M : Matrix (Fin n) (Fin n) Γ(G, ⊤),
      (∀ i j, Coalgebra.comul (R := ℝ) (M i j) = ∑ l, M i l ⊗ₜ[ℝ] M l j) ∧
      (∀ i j, Coalgebra.counit (R := ℝ) (M i j) = (1 : Matrix (Fin n) (Fin n) ℝ) i j) ∧
      ∀ (B : Type) [CommRing B] [Algebra ℝ B] (p : points ℝ G B),
        ∃ χ : Γ(G, ⊤) →ₐ[ℝ] B, ∀ i j, χ (M i j) = generalLinearPointHom G n B f p i j := by
  let : IsAffine G := isAffine_of_isAffineHom (G ↘ S)
  let : HopfAlgebra ℝ Γ(G, ⊤) :=
    AlgebraicGeometry.instHopfAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopOfGrpObjOverSchemeSpecAsOverOfIsAffine
      (R := RR) (G := G)
  let F : (CommHopfAlgCat ℝ)ᵒᵖ ⥤ Grp (Over S) := _root_.AlgebraicGeometry.hopfSpec RR
  let H := CommHopfAlgCat.of RR Γ(G, ⊤)
  let J := GeneralLinear.coordinateHopfAlgebra ℝ n
  let e : F.obj (op H) ≅ Grp.mk (G.asOver S) :=
    Langlands.ReductiveGroups.canonicalCoordinateHopfSpecIso RR G
  let hG : GeneralLinear.groupScheme ℝ n = F.obj (op J) := rfl
  let θ : op H ⟶ op J := (_root_.AlgebraicGeometry.hopfSpec.fullyFaithful (R := RR)).preimage
    (e.hom ≫ f ≫ eqToHom hG)
  have hθ : F.map θ = e.hom ≫ f ≫ eqToHom hG :=
    (_root_.AlgebraicGeometry.hopfSpec.fullyFaithful (R := RR)).map_preimage _
  let φ : J →ₐc[ℝ] H := θ.unop.hom
  let a (i j : Fin n) : J := GeneralLinear.coordinateHopfAlgebraAlgEquiv ℝ n
    (GeneralLinear.coordinateRingMap ℝ n (MvPolynomial.X (i, j)))
  let M : Matrix (Fin n) (Fin n) Γ(G, ⊤) := fun i j ↦ φ (a i j)
  dsimp only
  refine ⟨M, ?_, ?_, ?_⟩
  · intro i j
    have h := AlgHom.congr_fun (BialgHom.map_comp_comulAlgHom φ) (a i j)
    change (Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom)
      (Coalgebra.comul (R := ℝ) (a i j)) =
      Coalgebra.comul (R := ℝ) (M i j) at h
    rw [← h]
    change (Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom)
      (Coalgebra.comul (R := ℝ) (GeneralLinear.coordinateHopfAlgebraAlgEquiv ℝ n
      (GeneralLinear.coordinateRingMap ℝ n (MvPolynomial.X (i, j))))) = _
    rw [GeneralLinear.coordinateHopfAlgebra_comul_apply, GeneralLinear.comul_X]
    simp only [map_sum, Algebra.TensorProduct.map_tmul]
    rfl
  · intro i j
    have h := AlgHom.congr_fun (BialgHom.counitAlgHom_comp φ) (a i j)
    change Coalgebra.counit (R := ℝ) (M i j) = Coalgebra.counit (R := ℝ) (a i j) at h
    rw [h]
    change Coalgebra.counit (R := ℝ) (GeneralLinear.coordinateHopfAlgebraAlgEquiv ℝ n
      (GeneralLinear.coordinateRingMap ℝ n (MvPolynomial.X (i, j)))) = _
    rw [GeneralLinear.coordinateHopfAlgebra_counit_apply, GeneralLinear.counit_X, Matrix.one_apply]
  · intro B _ _ p
    let E := CommHopfAlgCat.mapMulEquivOfPresentation H B (rfl : F.obj (op H) = F.obj (op H))
    let χ := E.symm (p ≫ e.inv.hom.hom)
    have hχ : E χ = p ≫ e.inv.hom.hom := E.apply_symm_apply _
    have hh := CommHopfAlgCat.pointMulEquivOfPresentation_mapDomain B hG
      (rfl : F.obj (op H) = F.obj (op H))
      (GeneralLinear.groupSchemePointMulEquiv n B) E
      (GeneralLinear.groupSchemePointMulEquiv_apply_left n B)
      (CommHopfAlgCat.mapMulEquivOfPresentation_apply_left H B rfl rfl) θ.unop χ
    have hmap :
        (_root_.AlgebraicGeometry.hopfSpec RR).map θ.unop.op = e.hom ≫ f ≫ eqToHom hG := hθ
    rw [hmap] at hh
    have hcomp : e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 (G.asOver S) := by
      have h := congrArg (fun z : Grp.mk (G.asOver S) ⟶ Grp.mk (G.asOver S) ↦
        z.hom.hom) e.inv_hom_id
      simpa only [Grp.comp_hom_hom, Grp.id_hom_hom] using h
    have hrepr : (p ≫ e.inv.hom.hom) ≫ e.hom.hom.hom = p := by
      rw [Category.assoc, hcomp, Category.comp_id]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, hχ, Grp.comp_hom_hom,
      ← Category.assoc, hrepr] at hh
    refine ⟨χ.ofConv, fun i j ↦ ?_⟩
    change χ.ofConv (M i j) = GeneralLinear.schemePointsMulEquiv n B (p ≫ f.hom.hom) i j
    rw [GeneralLinear.schemePointsMulEquiv_apply, hh,
      MulEquiv.symm_apply_apply, CommHopfAlgCat.Hom.mapPointsFunctor_app_apply]
    rfl

end Langlands.RealCoveringGroups


namespace Langlands.AlgebraicGeometry.Comodule

variable {k A : Type*} [Field k] [Semiring A] [Bialgebra k A] {n : ℕ}

private def matrixCoaction (M : Matrix (Fin n) (Fin n) A) :
    (Fin n → k) →ₗ[k] ((Fin n → k) ⊗[k] A) :=
  (Pi.basisFun k (Fin n)).constr k fun j ↦
    ∑ i, Pi.basisFun k (Fin n) i ⊗ₜ[k] M i j

private theorem matrixCoaction_basis (M : Matrix (Fin n) (Fin n) A) (j : Fin n) :
    matrixCoaction M (Pi.basisFun k (Fin n) j) =
      ∑ i, Pi.basisFun k (Fin n) i ⊗ₜ[k] M i j :=
  (Pi.basisFun k (Fin n)).constr_basis k _ j

private def ofCoefficientMatrix (M : Matrix (Fin n) (Fin n) A)
    (hΔ : ∀ i j, (CoalgebraStruct.comul (R := k)) (M i j) =
      ∑ l, M i l ⊗ₜ[k] M l j)
    (hε : ∀ i j, (CoalgebraStruct.counit (R := k)) (M i j) =
      (1 : Matrix (Fin n) (Fin n) k) i j) :
    Comodule k A (Fin n → k) where
  coaction := matrixCoaction M
  coassoc := by
    apply (Pi.basisFun k (Fin n)).ext
    intro j
    simp only [LinearMap.comp_apply, matrixCoaction_basis, map_sum, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, hΔ, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
      LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul]
    rw [Finset.sum_comm]
  counit := by
    apply (Pi.basisFun k (Fin n)).ext
    intro j
    simp only [LinearMap.comp_apply, matrixCoaction_basis, map_sum, LinearMap.lTensor_tmul,
      hε, LinearEquiv.coe_coe, TensorProduct.rid_tmul, LinearMap.id_apply, Matrix.one_apply,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem contraction_ofCoefficientMatrix_basis (M : Matrix (Fin n) (Fin n) A)
    (hΔ : ∀ i j, (CoalgebraStruct.comul (R := k)) (M i j) =
      ∑ l, M i l ⊗ₜ[k] M l j)
    (hε : ∀ i j, (CoalgebraStruct.counit (R := k)) (M i j) =
      (1 : Matrix (Fin n) (Fin n) k) i j)
    (ℓ : A →ₗ[k] k) (j : Fin n) :
    (ofCoefficientMatrix M hΔ hε).contraction ℓ (Pi.basisFun k (Fin n) j) =
      ∑ i, ℓ (M i j) • Pi.basisFun k (Fin n) i := by
  change TensorProduct.rid k (Fin n → k)
    (LinearMap.lTensor (Fin n → k) ℓ (matrixCoaction M (Pi.basisFun k (Fin n) j))) = _
  rw [matrixCoaction_basis]
  simp


private theorem toMatrix_contraction_ofCoefficientMatrix (M : Matrix (Fin n) (Fin n) A)
    (hΔ : ∀ i j, (CoalgebraStruct.comul (R := k)) (M i j) =
      ∑ l, M i l ⊗ₜ[k] M l j)
    (hε : ∀ i j, (CoalgebraStruct.counit (R := k)) (M i j) =
      (1 : Matrix (Fin n) (Fin n) k) i j)
    (ℓ : A →ₗ[k] k) :
    LinearMap.toMatrixAlgEquiv (Pi.basisFun k (Fin n))
      ((ofCoefficientMatrix M hΔ hε).contraction ℓ) = M.map ℓ := by
  apply Matrix.ext
  intro i j
  rw [LinearMap.toMatrixAlgEquiv_apply, contraction_ofCoefficientMatrix_basis]
  simp [Pi.single_apply, Finset.sum_ite_eq]
end Langlands.AlgebraicGeometry.Comodule



open AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups
open scoped TensorProduct BigOperators CategoryTheory.MonObj
namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Applying a real linear functional entrywise to the matrix deviation
from the identity gives a nilpotent matrix for a unipotent group.

Blueprint: reductive_groups.unipotent_radical_definition
-/
theorem isNilpotent_generalLinear_matrix_sub_one_map_of_unipotent
    (G : Scheme) [G.Over S] [IsAlgebraicGroup G S]
    (hU : IsUnipotentAlgebraicGroup ℝ G) {n : ℕ}
    (f : Grp.mk (G.asOver S) ⟶ GeneralLinear.groupScheme ℝ n)
    (B : Type) [CommRing B] [Algebra ℝ B] (p : points ℝ G B) (ℓ : B →ₗ[ℝ] ℝ) :
    IsNilpotent (((generalLinearPointHom G n B f p).val - 1).map ℓ) := by
  let : IsAffine G := isAffine_of_isAffineHom (G ↘ S)
  let : HopfAlgebra ℝ Γ(G, ⊤) :=
    AlgebraicGeometry.instHopfAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopOfGrpObjOverSchemeSpecAsOverOfIsAffine
      (R := RR) (G := G)
  obtain ⟨M, hΔ, hε, hM⟩ := exists_generalLinear_coefficientMatrix G f
  obtain ⟨χ, hχ⟩ := hM B p
  let V := FGModuleCat.of ℝ (Fin n → ℝ)
  let ρ : Langlands.AlgebraicGeometry.Comodule ℝ Γ(G, ⊤) V := Comodule.ofCoefficientMatrix M hΔ hε
  let ε := (Bialgebra.counitAlgHom ℝ Γ(G, ⊤)).toLinearMap
  let L := ℓ.comp χ.toLinearMap - ℓ 1 • ε
  have hL : L 1 = 0 := by simp [L, ε]
  have hn := IsUnipotentAlgebraicGroup.isNilpotent_contraction ℝ hU V ρ L hL
  have hm := hn.map (LinearMap.toMatrixAlgEquiv (Pi.basisFun ℝ (Fin n))).toRingHom
  change IsNilpotent (LinearMap.toMatrixAlgEquiv (Pi.basisFun ℝ (Fin n))
    ((Comodule.ofCoefficientMatrix M hΔ hε).contraction L)) at hm
  rw [Comodule.toMatrix_contraction_ofCoefficientMatrix] at hm
  have heval : M.map L = ((generalLinearPointHom G n B f p).val - 1).map ℓ := by
    apply Matrix.ext
    intro i j
    change ℓ (χ (M i j)) - ℓ 1 * Coalgebra.counit (R := ℝ) (M i j) =
      ℓ ((generalLinearPointHom G n B f p) i j - (1 : Matrix (Fin n) (Fin n) B) i j)
    rw [hχ, hε, map_sub]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rwa [heval] at hm

private theorem matrix_pow_card_eq_zero_of_isNilpotent {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsNilpotent M) : M ^ n = 0 := by
  have h := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hM).eq_zero
  rw [sub_eq_zero, Fintype.card_fin] at h
  simpa only [h, map_pow, Polynomial.aeval_X] using M.aeval_self_charpoly

private theorem matrix_pow_eq_zero_of_forall_real_contractions
    {B : Type*} [CommRing B] [Algebra ℝ B] {n : ℕ} (M : Matrix (Fin n) (Fin n) B)
    (hM : ∀ ℓ : B →ₗ[ℝ] ℝ, IsNilpotent (M.map ℓ)) : M ^ n = 0 := by
  classical
  let entry (ij : Fin n × Fin n) := M ij.1 ij.2
  let W := Submodule.span ℝ (Set.range entry)
  let : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range entry)
  let b := Module.finBasis ℝ W
  let k := Fin (Module.finrank ℝ W)
  let w (i j : Fin n) : W := ⟨M i j, Submodule.subset_span ⟨(i,j), rfl⟩⟩
  choose ℓ hℓ using (fun a : k ↦ (b.coord a).exists_extend)
  have hcoord (i j : Fin n) (a : k) : ℓ a (M i j) = b.repr (w i j) a :=
    LinearMap.congr_fun (hℓ a) (w i j)
  let P : Matrix (Fin n) (Fin n) (MvPolynomial k ℝ) :=
    Matrix.of fun i j ↦ ∑ a : k, MvPolynomial.C (ℓ a (M i j)) * MvPolynomial.X a
  have he (x : k → ℝ) : (MvPolynomial.eval x).mapMatrix P =
      M.map (⇑(∑ a : k, x a • ℓ a : B →ₗ[ℝ] ℝ)) := by
    apply Matrix.ext
    intro i j
    change MvPolynomial.eval x (∑ a : k, MvPolynomial.C (ℓ a (M i j)) * MvPolynomial.X a) =
      (∑ a : k, x a • ℓ a : B →ₗ[ℝ] ℝ) (M i j)
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl (fun a _ ↦ mul_comm _ _)
  have hp : P ^ n = 0 := by
    apply Matrix.ext
    intro i j
    apply MvPolynomial.funext
    intro x
    have hx : (MvPolynomial.eval x).mapMatrix (P ^ n) = 0 := by
      rw [map_pow, he]
      exact matrix_pow_card_eq_zero_of_isNilpotent (hM _)
    exact congrArg (fun M' : Matrix (Fin n) (Fin n) ℝ ↦ M' i j) hx
  let e := (MvPolynomial.aeval (R := ℝ) (fun a : k ↦ (b a : B))).toRingHom
  have he' : e.mapMatrix P = M := by
    apply Matrix.ext
    intro i j
    change MvPolynomial.aeval (R := ℝ) (fun a : k ↦ (b a : B))
      (∑ a : k, MvPolynomial.C (ℓ a (M i j)) * MvPolynomial.X a) = M i j
    have hb := congrArg (fun z : W ↦ (z : B)) (b.sum_repr (w i j))
    simpa only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      hcoord, ← Algebra.smul_def, Submodule.coe_sum, Submodule.coe_smul] using hb
  rw [← he', ← map_pow, hp, map_zero]

/-- The matrix deviation from the identity is nilpotent at every point
of a unipotent group over a commutative real algebra.

Blueprint: reductive_groups.unipotent_radical_definition
-/
theorem isNilpotent_generalLinear_matrix_sub_one_of_unipotent
    (G : Scheme) [G.Over S] [IsAlgebraicGroup G S]
    (hU : IsUnipotentAlgebraicGroup ℝ G) {n : ℕ}
    (f : Grp.mk (G.asOver S) ⟶ GeneralLinear.groupScheme ℝ n)
    (B : Type) [CommRing B] [Algebra ℝ B] (p : points ℝ G B) :
    IsNilpotent ((generalLinearPointHom G n B f p).val - 1) :=
  ⟨n, matrix_pow_eq_zero_of_forall_real_contractions _
    (isNilpotent_generalLinear_matrix_sub_one_map_of_unipotent G hU f B p)⟩

/-- The image of each real point of a unipotent group has nilpotent
matrix deviation from the identity.

Blueprint: reductive_groups.unipotent_radical_definition
-/
theorem isNilpotent_generalLinear_real_matrix_sub_one_of_unipotent
    (G : Scheme) [G.Over S] [IsAlgebraicGroup G S]
    (hU : IsUnipotentAlgebraicGroup ℝ G) {n : ℕ}
    (f : Grp.mk (G.asOver S) ⟶ GeneralLinear.groupScheme ℝ n)
    (p : points ℝ G ℝ) :
    IsNilpotent ((generalLinearPointHom G n ℝ f p).val - 1) := by
  simpa only [LinearMap.id_coe, Matrix.map_id] using
    isNilpotent_generalLinear_matrix_sub_one_map_of_unipotent G hU f ℝ p LinearMap.id

/-- The infinitesimal matrix of a dual-number point of a unipotent group
is nilpotent in any algebraic matrix representation.

Blueprint: reductive_groups.unipotent_radical_definition
-/
theorem isNilpotent_generalLinear_dualNumber_matrix_snd_of_unipotent
    (G : Scheme) [G.Over S] [IsAlgebraicGroup G S]
    (hU : IsUnipotentAlgebraicGroup ℝ G) {n : ℕ}
    (f : Grp.mk (G.asOver S) ⟶ GeneralLinear.groupScheme ℝ n)
    (p : points ℝ G (DualNumber ℝ)) :
    IsNilpotent ((generalLinearPointHom G n (DualNumber ℝ) f p).val.map TrivSqZeroExt.snd) := by
  have h := isNilpotent_generalLinear_matrix_sub_one_map_of_unipotent G hU f (DualNumber ℝ) p
    (TrivSqZeroExt.sndHom ℝ ℝ)
  convert h using 1
  apply Matrix.ext
  intro i j
  change ((generalLinearPointHom G n (DualNumber ℝ) f p) i j).snd =
    (((generalLinearPointHom G n (DualNumber ℝ) f p) i j -
      (1 : Matrix (Fin n) (Fin n) (DualNumber ℝ)) i j)).snd
  rw [TrivSqZeroExt.snd_sub]
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

end Langlands.RealCoveringGroups

open AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti LieGroups
open scoped Manifold ContDiff Matrix.Norms.Operator
open Langlands.AlgebraicGeometry
namespace Langlands.RealCoveringGroups

section LieDifferential

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
attribute [local instance] LieRing.ofAssociativeRing
local instance matrixRepresentationMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance matrixRepresentationPointTopology (Y : Scheme) [Y.Over S]
    [GrpObj (Y.asOver S)] : TopologicalSpace (points ℝ Y ℝ) := realPointsTopology Y
local instance matrixRepresentationPointT2 (Y : Scheme) [Y.Over S]
    [GrpObj (Y.asOver S)] [IsAffine Y] : T2Space (points ℝ Y ℝ) := realPoints_t2Space Y
local instance matrixRepresentationPointChart (Y : Scheme) [Y.Over S]
    [GrpObj (Y.asOver S)] [IsAffine Y] [Smooth (Y ↘ S)] :
    ChartedSpace (Fin (realPointsDimension Y) → ℝ) (points ℝ Y ℝ) := realPointsChartedSpace Y
local instance matrixRepresentationPointLieGroup (Y : Scheme) [Y.Over S]
    [GrpObj (Y.asOver S)] [IsAffine Y] [Smooth (Y ↘ S)] :
    LieGroup 𝓘(ℝ, Fin (realPointsDimension Y) → ℝ) ∞ (points ℝ Y ℝ) := realPoints_lieGroup Y
local instance matrixRepresentationComplete (n : ℕ) : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) :=
  FiniteDimensional.complete ℝ _

variable (G : Scheme) [G.Over S] [IsAlgebraicGroup G S] [Smooth (G ↘ S)]
local instance matrixRepresentationAffine : IsAffine G := isAffine_of_isAffineHom (G ↘ S)
local notation "IG" => 𝓘(ℝ, Fin (realPointsDimension G) → ℝ)
local notation "Mat" n => Matrix (Fin n) (Fin n) ℝ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The Lie differential of the original matrix representation agrees
entrywise with the infinitesimal part of dual-number evaluation.

Blueprint: affine_group_schemes.real_points_linear_representation
-/
theorem generalLinear_differential_eq_dualNumber_snd {n : ℕ}
    (f : Grp.mk (G.asOver S) ⟶ GeneralLinear.groupScheme ℝ n)
    (hf : ContMDiff IG 𝓘(ℝ, Mat n) ∞ (generalLinearRealPointHom G n f))
    (v : GroupLieAlgebra IG (points ℝ G ℝ)) :
    LieGroups.unitsLieAlgebraEquiv (A := Mat n)
      (LieGroups.homLieHom (generalLinearRealPointHom G n f) hf v) =
    (generalLinearPointHom G n (DualNumber ℝ) f
      (realPointTangent G (1 : points ℝ G ℝ) v).val).val.map TrivSqZeroExt.snd := by
  let r := generalLinearRealPointHom G n f
  let g : points ℝ G ℝ → Mat n := Units.val ∘ r
  have hval : ContMDiff 𝓘(ℝ, Mat n) 𝓘(ℝ, Mat n) ∞ (Units.val : (Mat n)ˣ → Mat n) :=
    Units.contMDiff_val
  have hg : ContMDiff IG 𝓘(ℝ, Mat n) ∞ g := hval.comp hf
  have hD := mfderiv_comp_apply_of_eq (1 : points ℝ G ℝ)
    (hval.mdifferentiableAt (x := (1 : (Mat n)ˣ)) (by simp))
    (hf.mdifferentiableAt (x := (1 : points ℝ G ℝ)) (by simp)) r.map_one v
  rw [← LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val] at hD
  change mvfderiv IG g (1 : points ℝ G ℝ) v =
    LieGroups.unitsLieAlgebraEquiv (A := Mat n) (LieGroups.homLieHom r hf v) at hD
  rw [← hD]
  apply Matrix.ext
  intro i j
  let e : (Mat n) →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  obtain ⟨a, ha⟩ := exists_evaluation_generalLinearPointHom_entry G n f i j
  have heval : (fun p ↦ realPointsEvaluation G p a) = e ∘ g := by
    funext p
    exact ha ℝ p
  have he : MDifferentiableAt 𝓘(ℝ, Mat n) 𝓘(ℝ, ℝ) e (g (1 : points ℝ G ℝ)) :=
    (e.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
  have hb := _root_.mvfderiv_comp_apply (1 : points ℝ G ℝ) he (hg.mdifferentiableAt (by simp)) v
  rw [← heval] at hb
  have he' : mvfderiv 𝓘(ℝ, Mat n) e (g (1 : points ℝ G ℝ)) = e := by
    apply ContinuousLinearMap.ext
    intro z
    change (mfderiv 𝓘(ℝ, Mat n) 𝓘(ℝ, ℝ) e (g (1 : points ℝ G ℝ))) z = e z
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  rw [he'] at hb
  let p := (realPointTangent G (1 : points ℝ G ℝ) v).val
  have hp := ha (DualNumber ℝ) p
  change pointAlgHom G p a = (generalLinearPointHom G n (DualNumber ℝ) f p) i j at hp
  have ht := congrArg (fun z : DualNumber ℝ ↦ z.snd)
    (hp.symm.trans (pointAlgHom_realTangent_coordinates G v a))
  exact hb.symm.trans ht.symm


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The differential image of a smooth unipotent algebraic group consists
of adjoint-nilpotent elements in the Lie algebra of its smooth target.

Blueprint: reductive_groups.unipotent_radical_definition
-/
theorem isNilpotent_ad_of_unipotent_realPointDifferential
    (H : Scheme) [H.Over S] [IsAlgebraicGroup H S] [IsAffine H] [Smooth (H ↘ S)]
    (hU : Langlands.ReductiveGroups.IsUnipotentAlgebraicGroup ℝ H)
    (f : H ⟶ G) [f.IsOver S] [IsMonHom (f.asOver S)]
    (v : GroupLieAlgebra 𝓘(ℝ, Fin (realPointsDimension H) → ℝ) (points ℝ H ℝ)) :
    IsNilpotent (LieAlgebra.ad ℝ (GroupLieAlgebra IG (points ℝ G ℝ))
      (LieGroups.homLieHom (realPointsMap f) (contMDiff_realPointsMap H f) v)) := by
  obtain ⟨n, j, hj⟩ := exists_closedImmersion_generalLinear (k := ℝ) G
  let : IsClosedImmersion j.hom.hom.left := hj
  let r := generalLinearRealPointHom G n j
  have hr : ContMDiff IG 𝓘(ℝ, Mat n) ∞ r := TauCeti.Lie.contMDiff_of_continuous_monoidHom r
    (continuous_generalLinearRealPointHom G n j)
  let q := (realPointsMap f : points ℝ H ℝ →* points ℝ G ℝ)
  have hq := contMDiff_realPointsMap H f
  let u : Grp.mk (H.asOver S) ⟶ GeneralLinear.groupScheme ℝ n := Grp.homMk (f.asOver S) ≫ j
  let s := generalLinearRealPointHom H n u
  have hs : s = r.comp q := by
    apply MonoidHom.ext
    intro p
    change GeneralLinear.schemePointsMulEquiv n ℝ (p ≫ u.hom.hom) =
      GeneralLinear.schemePointsMulEquiv n ℝ ((p ≫ f.asOver S) ≫ j.hom.hom)
    simp only [u, Grp.comp_hom_hom, Grp.homMk_hom_hom, Category.assoc]
  have hsmooth : ContMDiff 𝓘(ℝ, Fin (realPointsDimension H) → ℝ) 𝓘(ℝ, Mat n) ∞ s := by
    rw [hs]
    exact hr.comp hq
  let ρ := (LieGroups.unitsLieAlgebraEquiv (A := Mat n)).toLieHom.comp (LieGroups.homLieHom r hr)
  have hri : Function.Injective r := injective_generalLinearRealPointHom G n j
  let : Finite r.ker := by
    rw [r.ker_eq_bot_iff.mpr hri]
    infer_instance
  have hinj : Function.Injective ρ := (LieGroups.unitsLieAlgebraEquiv (A := Mat n)).injective.comp
    (injective_mfderiv_of_finite_ker r hr)
  let x := LieGroups.homLieHom q hq v
  have hn : IsNilpotent (ρ x) := by
    have hm := isNilpotent_generalLinear_dualNumber_matrix_snd_of_unipotent H hU u
      (realPointTangent H (1 : points ℝ H ℝ) v).val
    rw [← generalLinear_differential_eq_dualNumber_snd H u hsmooth v] at hm
    have hcomp : LieGroups.homLieHom s hsmooth =
        (LieGroups.homLieHom r hr).comp (LieGroups.homLieHom q hq) := by
      have hcongr (a b : points ℝ H ℝ →* (Mat n)ˣ)
          (ha : ContMDiff 𝓘(ℝ, Fin (realPointsDimension H) → ℝ) 𝓘(ℝ, Mat n) ∞ a)
          (hb : ContMDiff 𝓘(ℝ, Fin (realPointsDimension H) → ℝ) 𝓘(ℝ, Mat n) ∞ b)
          (hab : a = b) : LieGroups.homLieHom a ha = LieGroups.homLieHom b hb := by
        subst b
        rfl
      exact (hcongr s (r.comp q) hsmooth (hr.comp hq) hs).trans
        (LieGroups.homLieHom_comp q r hq hr)
    rw [hcomp] at hm
    exact hm
  obtain ⟨d, hd⟩ := LieAlgebra.ad_nilpotent_of_nilpotent (R := ℝ) hn
  refine ⟨d, LinearMap.ext fun y ↦ hinj ?_⟩
  change ρ (((LieAlgebra.ad ℝ _ x) ^ d) y) = ρ 0
  rw [ρ.map_ad_pow, hd, LinearMap.zero_apply, map_zero]
end LieDifferential

end Langlands.RealCoveringGroups
