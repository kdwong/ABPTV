import LanglandsLean.AlgebraicGroups.Tori.SplitTorusScheme
import TauCeti.Algebra.AlgebraicGroup.Representation.Embedding
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SchemePoints
import TauCeti.AlgebraicGeometry.AffineGroupScheme.ClosedImmersion
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Diagonal representations of split tori -/

noncomputable section

open scoped TensorProduct
open TauCeti

namespace Langlands.Tori

variable {M : Type*} [AddCommGroup M]

universe u

variable {k : Type u} [Field k]

@[instance_reducible]
private def diagonalWeightComodule {n : ℕ} (w : Fin n → M) :
    Comodule k (AddMonoidAlgebra k M) (Fin n → k) where
  coact := (Pi.basisFun k (Fin n)).constr k fun j ↦
    Pi.basisFun k (Fin n) j ⊗ₜ[k] AddMonoidAlgebra.single (w j) 1
  coassoc := by
    apply (Pi.basisFun k (Fin n)).ext
    intro j
    simp
  lTensor_counit_comp_coact := by
    apply (Pi.basisFun k (Fin n)).ext
    intro j
    simp

private theorem diagonalWeightComodule_coefficientMatrix {n : ℕ} (w : Fin n → M) :
    letI := diagonalWeightComodule (k := k) w
    Comodule.coefficientMatrix (C := AddMonoidAlgebra k M) (Pi.basisFun k (Fin n)) =
      Matrix.diagonal (fun j ↦ AddMonoidAlgebra.single (w j) (1 : k)) := by
  let := diagonalWeightComodule (k := k) w
  ext i j
  rw [Comodule.coefficientMatrix_apply, Comodule.matrixCoefficient_def]
  have hc : Comodule.coact (R := k) (C := AddMonoidAlgebra k M) (Pi.basisFun k (Fin n) j) =
      Pi.basisFun k (Fin n) j ⊗ₜ[k] AddMonoidAlgebra.single (w j) 1 :=
    (Pi.basisFun k (Fin n)).constr_basis k _ j
  rw [hc]
  by_cases h : i = j <;> simp [h, Module.Basis.coord_apply]

private theorem surjective_coordinateBialgHom_of_span_eq_top {n : ℕ} (w : Fin n → M)
    (hw : Submodule.span ℤ (Set.range w) = ⊤) :
    letI := diagonalWeightComodule (k := k) w
    Function.Surjective (Comodule.coordinateBialgHom (H := AddMonoidAlgebra k M)
      (Pi.basisFun k (Fin n))) := by
  let := diagonalWeightComodule (k := k) w
  let φ := Comodule.coordinateBialgHom (H := AddMonoidAlgebra k M) (Pi.basisFun k (Fin n))
  let L : AddSubgroup M :=
    { carrier := {m | AddMonoidAlgebra.single m (1 : k) ∈ φ.toAlgHom.range}
      zero_mem' := by
        change AddMonoidAlgebra.single (0 : M) (1 : k) ∈ φ.toAlgHom.range
        rw [← AddMonoidAlgebra.one_def]
        exact φ.toAlgHom.range.one_mem
      add_mem' := by
        intro x y hx hy
        change AddMonoidAlgebra.single (x + y) (1 : k) ∈ φ.toAlgHom.range
        rw [← one_mul (1 : k), ← AddMonoidAlgebra.single_mul_single]
        exact φ.toAlgHom.range.mul_mem hx hy
      neg_mem' := by
        rintro m ⟨a, ha⟩
        refine ⟨HopfAlgebra.antipode k a, ?_⟩
        change φ (HopfAlgebra.antipode k a) = AddMonoidAlgebra.single (-m) (1 : k)
        rw [BialgHomClass.map_antipode, show φ a = AddMonoidAlgebra.single m (1 : k) from ha,
          AddMonoidAlgebra.antipode_single, HopfAlgebra.antipode_one] }
  have hweights : Set.range w ⊆ L := by
    rintro _ ⟨j, rfl⟩
    refine ⟨GeneralLinear.coordinateHopfAlgebraAlgEquiv k n
      (GeneralLinear.coordinateRingMap k n (MvPolynomial.X (j, j))), ?_⟩
    exact (Comodule.coordinateBialgHom_X (Pi.basisFun k (Fin n)) j j).trans (by
      rw [diagonalWeightComodule_coefficientMatrix (k := k) w, Matrix.diagonal_apply_eq])
  have hL := (AddSubgroup.closure_le L).mpr hweights
  rw [← Submodule.span_int_eq_addSubgroupClosure, hw] at hL
  intro a
  suffices a ∈ φ.toAlgHom.range from this
  induction a using AddMonoidAlgebra.induction_on with
  | of m =>
      exact hL (by simp : m ∈ (⊤ : Submodule ℤ M).toAddSubgroup)
  | add a b ha hb =>
      exact φ.toAlgHom.range.add_mem ha hb
  | smul c a ha =>
      exact φ.toAlgHom.range.smul_mem ha c

/-- A generating family of lattice weights gives a surjective coordinate morphism
from the general linear group, with the prescribed diagonal entries on points. -/
theorem exists_surjective_diagonalWeight_bialgHom {n : ℕ} (w : Fin n → M)
    (hw : Submodule.span ℤ (Set.range w) = ⊤) :
    ∃ φ : GeneralLinear.coordinateHopfAlgebra k n →ₐc[k] AddMonoidAlgebra k M,
      Function.Surjective φ ∧
      ∀ (B : Type u) [CommRing B] [Algebra k B] (e : AddMonoidAlgebra k M →ₐ[k] B),
        (GeneralLinear.pointsMulEquiv n (WithConv.toConv (e.comp φ.toAlgHom)) :
          Matrix (Fin n) (Fin n) B) =
          Matrix.diagonal (fun i ↦ e (AddMonoidAlgebra.single (w i) 1)) := by
  let := diagonalWeightComodule (k := k) w
  refine ⟨Comodule.coordinateBialgHom (Pi.basisFun k (Fin n)),
    surjective_coordinateBialgHom_of_span_eq_top (k := k) w hw, ?_⟩
  intro B _ _ e
  rw [AlgHom.pointsMulEquiv_comp_coordinateBialgHom,
    diagonalWeightComodule_coefficientMatrix (k := k) w]
  exact Matrix.diagonal_map (f := e) (map_zero e)


section Scheme

open _root_.AlgebraicGeometry CategoryTheory Opposite
open _root_.AlgebraicGeometry.Scheme
open Langlands.AlgebraicGeometry Langlands.Tori AlgHomPointsPresheaf
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false in
def diagonalSpectrumIso {K L : Type u} [Field K] [AddCommGroup L] :
    Grp.mk (diagGroupOver (.of K) L) ≅
      (_root_.AlgebraicGeometry.hopfSpec (.of K)).obj
        (op (CommHopfAlgCat.of K (AddMonoidAlgebra K L))) := by
  let R : CommRingCat.{u} := CommRingCat.of K
  let H := AddMonoidAlgebra K L
  let Y := (_root_.AlgebraicGeometry.hopfSpec R).obj (op (CommHopfAlgCat.of K H))
  let E : yonedaGrp.obj Y ≅ pointsPresheaf R H :=
    NatIso.ofComponents (fun T ↦ by
      letI : Algebra K Γ(T.unop.left, ⊤) := gammaAlgebra R T.unop
      letI : Group (H →ₐ[K] Γ(T.unop.left, ⊤)) := AlgHomGroup.instGroup
      let conv : WithConv (H →ₐ[K] Γ(T.unop.left, ⊤)) ≃*
          (H →ₐ[K] Γ(T.unop.left, ⊤)) :=
        { toEquiv := WithConv.equiv _
          map_mul' := by intro a b; rfl }
      exact MulEquiv.toGrpIso
        ((TauCeti.CommHopfAlgCat.schemePointsAlgΓMulEquiv H T.unop).trans conv))
      (by
        intro T U f
        apply GrpCat.hom_ext
        apply MonoidHom.ext
        intro p
        let : Algebra K Γ(T.unop.left, ⊤) := gammaAlgebra R T.unop
        let : Algebra K Γ(U.unop.left, ⊤) := gammaAlgebra R U.unop
        change (WithConv.ofConv
          (TauCeti.CommHopfAlgCat.schemePointsAlgΓMulEquiv H U.unop (f.unop ≫ p))) =
            (gammaAlgHom R f.unop).comp (WithConv.ofConv
              (TauCeti.CommHopfAlgCat.schemePointsAlgΓMulEquiv H T.unop p))
        rw [TauCeti.CommHopfAlgCat.schemePointsAlgΓMulEquiv_precomp]
        rfl)
  exact yonedaGrpFullyFaithful.preimageIso
    ((yonedaGrpObjIsoOfRepresentableBy (diagGroupOver R L) (pointsPresheaf R H)
      (specRepresentability R H)).trans E.symm)

set_option backward.isDefEq.respectTransparency false in
/-- A generating family of lattice weights embeds the associated split torus
into the general linear group with the prescribed diagonal matrix entries.

Blueprint: tori.diagonal_weight_embedding
-/
theorem exists_closedImmersion_diagonalWeights {K L : Type u} [Field K] [AddCommGroup L]
    [Module.Finite ℤ L] [Module.Free ℤ L] {n : ℕ} (w : Fin n → L)
    (hw : Submodule.span ℤ (Set.range w) = ⊤) :
    let H := AddMonoidAlgebra K L
    let D := (_root_.AlgebraicGeometry.hopfSpec (.of K)).obj (op (CommHopfAlgCat.of K H))
    IsSplitTorus K D ∧
    ∃ j : D ⟶ GeneralLinear.groupScheme K n, IsClosedImmersion j.hom.hom.left ∧
      ∀ (B : Type u) [CommRing B] [Algebra K B] (e : H →ₐ[K] B),
        let p : (Spec (.of B)).asOver (Spec (.of K)) ⟶ D.X :=
          (Spec.map (CommRingCat.ofHom e.toRingHom)).asOver (Spec (.of K))
        (GeneralLinear.schemePointsMulEquiv n B (p ≫ j.hom.hom) : Matrix (Fin n) (Fin n) B) =
          Matrix.diagonal (fun i ↦ e (AddMonoidAlgebra.single (w i) 1)) := by
  let H := AddMonoidAlgebra K L
  let R := CommRingCat.of K
  let D := (_root_.AlgebraicGeometry.hopfSpec R).obj (op (CommHopfAlgCat.of K H))
  have hsplit : IsSplitTorus K D :=
    IsSplitTorus.of_iso K (diagonalSpectrumIso (K := K) (L := L)).symm
      (isSplitTorus_splitTorus K (FGModuleCat.of ℤ L))
  obtain ⟨φ, hφ, hdiag⟩ := exists_surjective_diagonalWeight_bialgHom (k := K) w hw
  let j : D ⟶ GeneralLinear.groupScheme K n :=
    (_root_.AlgebraicGeometry.hopfSpec R).map (CommHopfAlgCat.ofHom φ).op ≫
      eqToHom (GeneralLinear.groupScheme_def K n).symm
  refine ⟨hsplit, j, ?_, ?_⟩
  · exact (CommHopfAlgCat.isClosedImmersion_hopfSpec_map_comp_eqToHom_iff
      (GeneralLinear.groupScheme_def K n) _).mpr hφ
  · intro B _ _ e
    let p : (Spec (.of B)).asOver (Spec R) ⟶ D.X :=
      (Spec.map (CommRingCat.ofHom e.toRingHom)).asOver (Spec R)
    have hp : p ≫ j.hom.hom =
        GeneralLinear.groupSchemePointMulEquiv n B (WithConv.toConv (e.comp φ.toAlgHom)) := by
      apply Over.OverMorphism.ext
      rw [GeneralLinear.groupSchemePointMulEquiv_apply_left]
      change Spec.map (CommRingCat.ofHom e.toRingHom) ≫
          Spec.map (CommRingCat.ofHom φ.toAlgHom.toRingHom) ≫
          eqToHom (GeneralLinear.groupScheme_X_left K n).symm = _
      rw [← Spec.map_comp_assoc]
      rfl
    change (GeneralLinear.schemePointsMulEquiv n B (p ≫ j.hom.hom) :
      Matrix (Fin n) (Fin n) B) = _
    rw [hp, GeneralLinear.schemePointsMulEquiv_groupSchemePointMulEquiv]
    exact hdiag B e


end Scheme

end Langlands.Tori
