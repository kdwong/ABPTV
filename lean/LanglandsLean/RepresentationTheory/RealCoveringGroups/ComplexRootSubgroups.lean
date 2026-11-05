import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicNormalizerQuotient
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRootProduct
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedMatrixRepresentation

/-! # The opposite root subgroups on the original complex points -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open CategoryTheory.CartesianMonoidalCategory
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj MonoidalCategory

namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "CC" => CommRingCat.of ℂ
local notation "Sℝℂ" => specOver ℝ ℂ
local notation "Sℂ" => 𝟙_ (Over (Spec CC))
local notation "Fℂ" => Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)))
local notation "L" => specOver ℝ (Polynomial ℝ)

variable {κ : Type} {G : Grp (Over (Spec RR))}

local instance complexRootSubgroupsIsAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

/-- The union of the complex points of the indicated root curves. -/
def complexRootCurvePoints (u : κ → (L ⟶ G.X)) (roots : List κ) : Set (Sℝℂ ⟶ G.X) :=
  {g | ∃ i ∈ roots, ∃ t : ℂ, g = specOverHom ℝ (Polynomial.aeval t) ≫ u i}

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- For the actual ordered product of root curves and a torus, the
matrix support of the individual curves suffices for the dominant-product
criterion. The opposite subgroups are obtained by adjoining the torus
conjugates of these curves.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem mem_complexTorus_of_mem_normalizer_of_root_curves
    [Finite κ] [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    (P : Subobject G) (hP : IsGeometricMaximalTorus ℝ ℂ G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec RR))))
    (u : κ → (L ⟶ G.X)) (neg pos : List κ)
    [IsDominant ((Fℂ).map (orderedRootProduct P.arrow u neg pos)).left]
    {d : ℕ} (ρ : (Sℝℂ ⟶ G.X) →* (Matrix (Fin d) (Fin d) ℂ)ˣ)
    (hρ : Function.Injective ρ) (w : Fin d → ℝ)
    (hdiag : ∀ t ∈ subgroupSchemePoints G P Sℝℂ,
      ∃ a : Fin d → ℂ, (ρ t : Matrix (Fin d) (Fin d) ℂ) = Matrix.diagonal a)
    (hsep : ∀ i j, w i ≠ w j → ∃ t ∈ subgroupSchemePoints G P Sℝℂ,
      (ρ t : Matrix (Fin d) (Fin d) ℂ) i i ≠ (ρ t : Matrix (Fin d) (Fin d) ℂ) j j)
    (hInv : ∀ i (t : ℂ), specOverHom ℝ (Polynomial.aeval (-t)) ≫ u i =
      (specOverHom ℝ (Polynomial.aeval t) ≫ u i)⁻¹)
    (hPos : ∀ i ∈ pos, ∀ t : ℂ, ∀ a b, w a ≤ w b →
      (ρ (specOverHom ℝ (Polynomial.aeval t) ≫ u i) : Matrix (Fin d) (Fin d) ℂ) a b =
        (1 : Matrix (Fin d) (Fin d) ℂ) a b)
    (hNeg : ∀ i ∈ neg, ∀ t : ℂ, ∀ a b, w b ≤ w a →
      (ρ (specOverHom ℝ (Polynomial.aeval t) ≫ u i) : Matrix (Fin d) (Fin d) ℂ) a b =
        (1 : Matrix (Fin d) (Fin d) ℂ) a b)
    (n : Sℝℂ ⟶ G.X)
    (hnT : n ∈ Subgroup.normalizer (subgroupSchemePoints G P Sℝℂ : Set _))
    (hnPos : n ∈ Subgroup.normalizer (complexRootCurvePoints u pos)) :
    n ∈ subgroupSchemePoints G P Sℝℂ := by
  let T := subgroupSchemePoints G P Sℝℂ
  let : GrpObj ((Fℂ).obj G.X) := ((Fℂ).mapGrp.obj G).grp
  let E := complexPointMulEquiv G
  let X := specOver ℝ (MvPolynomial κ ℝ) ⊗ (P : Grp (Over (Spec RR))).X
  let f := orderedRootProduct P.arrow u neg pos
  obtain ⟨hfin, hirr⟩ := complex_rootProductSource_finiteType_irreducible (κ := κ)
    hT hP.isTorusSplitBy
  let : LocallyOfFiniteType ((Fℂ).obj X).hom := hfin
  let : IrreducibleSpace ((Fℂ).obj X).left := hirr
  let : IrreducibleSpace ((Fℂ).obj G.X).left :=
    irreducibleSpace_complexification_of_geometricallyConnected G
  have hinv (l : List κ) : ∀ x ∈ complexRootCurvePoints u l,
      x⁻¹ ∈ complexRootCurvePoints u l := by
    rintro _ ⟨i, hi, t, rfl⟩
    exact ⟨i, hi, -t, (hInv i t).symm⟩
  obtain ⟨U, hSU, hTU, hnormU, hU⟩ := exists_normalized_subgroup_of_matrix_support
    ρ w T (complexRootCurvePoints u pos) hdiag (hinv pos)
      (by rintro _ ⟨i, hi, t, rfl⟩; exact hPos i hi t)
  obtain ⟨V, hSV, hTV, _, hV⟩ := exists_normalized_subgroup_of_matrix_support
    (O := ℝᵒᵈ) ρ w T (complexRootCurvePoints u neg) hdiag (hinv neg)
      (by rintro _ ⟨i, hi, t, rfl⟩; exact hNeg i hi t)
  let r := ρ.comp E.symm.toMonoidHom
  have hr (x : Sℝℂ ⟶ G.X) : r (E x) = ρ x := by
    change ρ (E.symm (E x)) = ρ x
    rw [E.symm_apply_apply]
  have hmap {A B : Subgroup (Sℝℂ ⟶ G.X)} (h : A ≤ Subgroup.normalizer (B : Set _)) :
      A.map E.toMonoidHom ≤ Subgroup.normalizer (B.map E.toMonoidHom : Set _) :=
    (Subgroup.map_mono h).trans (Subgroup.le_normalizer_map E.toMonoidHom)
  have hprod (q : Sℂ ⟶ (Fℂ).obj X) :
      ∃ b ∈ T.map E.toMonoidHom ⊔ V.map E.toMonoidHom, ∃ v ∈ U.map E.toMonoidHom,
        q ≫ (Fℂ).map f = b * v := by
    obtain ⟨p, rfl⟩ := (complexPointEquiv X).surjective q
    obtain ⟨x, t, rfl⟩ := exists_orderedRootProduct_parameters p
    let c (i : κ) := specOverHom ℝ (Polynomial.aeval (x i)) ≫ u i
    let a := t ≫ P.arrow.hom.hom
    have ha : a ∈ T := (mem_subgroupSchemePoints_iff G P Sℝℂ _).mpr ⟨t, rfl⟩
    have hlist (l : List κ) (Q : Subgroup (Sℝℂ ⟶ G.X))
        (hQ : complexRootCurvePoints u l ⊆ Q) : (l.map c).prod ∈ Q := by
      apply Q.list_prod_mem
      rintro _ hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      exact hQ ⟨i, hi, x i, rfl⟩
    refine ⟨E ((neg.map c).prod * a), ?_, E ((pos.map c).prod),
      ⟨_, hlist pos U hSU, rfl⟩, ?_⟩
    · rw [map_mul]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_right ⟨_, hlist neg V hSV, rfl⟩)
        (Subgroup.mem_sup_left ⟨_, ha, rfl⟩)
    · rw [complexPointEquiv_natural, ← complexPointMulEquiv_apply, ← map_mul]
      exact congrArg E (orderedRootProduct_eval P.arrow u neg pos x t)
  have hnU : n ∈ Subgroup.normalizer (U : Set _) := hnormU ⟨hnT, hnPos⟩
  have h := mem_torus_of_mem_normalizer_of_dominant_product_and_matrix_support ((Fℂ).map f)
    (T.map E.toMonoidHom) (U.map E.toMonoidHom) (V.map E.toMonoidHom)
    r (hρ.comp E.symm.injective) w
    (by
      rintro _ ⟨t, ht, rfl⟩
      change ∃ a, (r (E t) : Matrix (Fin d) (Fin d) ℂ) = Matrix.diagonal a
      rw [hr]
      exact hdiag t ht)
    (by
      intro i j hij
      obtain ⟨t, ht, htd⟩ := hsep i j hij
      refine ⟨E t, ⟨t, ht, rfl⟩, ?_⟩
      change (r (E t) : Matrix (Fin d) (Fin d) ℂ) i i ≠
        (r (E t) : Matrix (Fin d) (Fin d) ℂ) j j
      rw [hr]
      exact htd)
    (by
      rintro _ ⟨v, hv, rfl⟩ i j hij
      change (r (E v) : Matrix (Fin d) (Fin d) ℂ) i j = (1 : Matrix (Fin d) (Fin d) ℂ) i j
      rw [hr]
      exact hU v hv i j hij)
    (by
      rintro _ ⟨v, hv, rfl⟩ i j hij
      change (r (E v) : Matrix (Fin d) (Fin d) ℂ) i j = (1 : Matrix (Fin d) (Fin d) ℂ) i j
      rw [hr]
      exact hV v hv i j hij)
    (hmap hTU) (hmap hTV) hprod (E n)
    (Subgroup.le_normalizer_map E.toMonoidHom ⟨n, hnT, rfl⟩)
    (Subgroup.le_normalizer_map E.toMonoidHom ⟨n, hnU, rfl⟩)
  obtain ⟨t, ht, he⟩ := h
  exact E.injective he ▸ ht

end Langlands.RealCoveringGroups
