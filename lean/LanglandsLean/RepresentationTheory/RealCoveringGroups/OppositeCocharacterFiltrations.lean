import LanglandsLean.AlgebraicGroups.Tori.SplitTorusSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationAlgebraAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicImaginaryCentralizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanFiniteness

/-! # The intersection of opposite cocharacter filtrations -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology

set_option backward.isDefEq.respectTransparency false in
/-- A split torus whose real points are stable under an algebraic Cartan
involution is inverted by that involution if the real fixed subgroup is compact.

Blueprint: unitary_shimura.opposite_cocharacter_filtrations
-/
theorem cartanInvolution_inverts_stable_splitTorus
    (G : Grp (Over S)) [IsAffine G.X.left] (P : Subobject G)
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ (P : Grp (Over S)))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (pt ⟶ G.X))
    (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hstable : ∀ x ∈ subgroupSchemePoints G P pt, θ x ∈ subgroupSchemePoints G P pt)
    [CompactSpace (cartanFixedSubgroup θ)] :
    P.arrow.hom.hom ≫ ϑ.hom.hom = (P.arrow.hom.hom)⁻¹ := by
  let A := subgroupSchemePoints G P pt
  have hθ : Function.Involutive θ := by
    intro x
    rw [hreal (θ x), hreal x, Category.assoc, ← Grp.comp_hom_hom, hϑ,
      Grp.id_hom_hom, Category.comp_id]
  have hmap : A.map θ.toMonoidHom = A := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hstable y hy
    · intro hx
      exact ⟨θ x, hstable x hx, hθ x⟩
  have hA : borelThetaIntersection θ A = A := by
    change A ⊓ A.map θ.toMonoidHom = A
    rw [hmap, inf_idem]
  exact (cartanInvolution_inverts_splitCartan G P hP hT ϑ hϑ θ hreal A hA).1

section Filtration

variable {G : Grp (Over S)} {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n)
  [IsClosedImmersion f.hom.hom.left]

set_option backward.isDefEq.respectTransparency false in
private theorem cocharacterFiltrationAlgebraPoints_mem_of_comp
    (m w : Fin n → ℤ) (c : 𝔾ₘ R ⟶ G) (ϑ : G ⟶ G)
    (hc : ∀ u : ℝˣ, (generalLinearRealPointHom G.X.left n f (cocharacterRealMap c u) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ)))
    (hcϑ : ∀ u : ℝˣ, (generalLinearRealPointHom G.X.left n f (cocharacterRealMap (c ≫ ϑ) u) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ w i : ℝˣ) : ℝ)))
    (B : Type) [CommRing B] [Algebra ℝ B] {x : specOver ℝ B ⟶ G.X}
    (hx : x ∈ cocharacterFiltrationAlgebraPoints f m B) :
    x ≫ ϑ.hom.hom ∈ cocharacterFiltrationAlgebraPoints f w B := by
  obtain ⟨curve, hcurve⟩ := (mem_cocharacterFiltrationAlgebraPoints_iff_exists_extension f m B c hc x).mp hx
  refine (mem_cocharacterFiltrationAlgebraPoints_iff_exists_extension f w B (c ≫ ϑ) hcϑ _).mpr
    ⟨curve ≫ ϑ.hom.hom, ?_⟩
  dsimp only at hcurve ⊢
  rw [← Category.assoc, hcurve, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp]
  simp only [Grp.comp_hom_hom, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- An algebraic involution carries the filtration of a cocharacter to the
filtration of its composite with that involution, on all algebra-valued points.

Blueprint: unitary_shimura.opposite_cocharacter_filtrations
-/
theorem cocharacterFiltrationAlgebraPoints_map_eq_of_involution
    (m w : Fin n → ℤ) (c : 𝔾ₘ R ⟶ G) (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (hc : ∀ u : ℝˣ, (generalLinearRealPointHom G.X.left n f (cocharacterRealMap c u) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ)))
    (hcϑ : ∀ u : ℝˣ, (generalLinearRealPointHom G.X.left n f (cocharacterRealMap (c ≫ ϑ) u) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ w i : ℝˣ) : ℝ)))
    (B : Type) [CommRing B] [Algebra ℝ B] :
    (cocharacterFiltrationAlgebraPoints f m B).map (((yonedaGrp.map ϑ).app (op (specOver ℝ B))).hom) =
      cocharacterFiltrationAlgebraPoints f w B := by
  have hcc : (c ≫ ϑ) ≫ ϑ = c := by rw [Category.assoc, hϑ, Category.comp_id]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact cocharacterFiltrationAlgebraPoints_mem_of_comp f m w c ϑ hc hcϑ B hy
  · intro hx
    refine ⟨x ≫ ϑ.hom.hom, cocharacterFiltrationAlgebraPoints_mem_of_comp f w m (c ≫ ϑ) ϑ hcϑ
      (by rw [hcc]; exact hc) B hx, ?_⟩
    change (x ≫ ϑ.hom.hom) ≫ ϑ.hom.hom = x
    rw [Category.assoc, ← Grp.comp_hom_hom, hϑ, Grp.id_hom_hom, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The two opposite weight filtrations intersect in the centralizer of a
cocharacter value at a real unit greater than one.

Blueprint: unitary_shimura.opposite_cocharacter_filtrations
-/
theorem inf_cocharacterFiltrationAlgebraPoints_neg_eq_centralizer
    (m : Fin n → ℤ) (c : 𝔾ₘ R ⟶ G) (u : ℝˣ) (hu : 1 < (u : ℝ))
    (hc : (generalLinearRealPointHom G.X.left n f (cocharacterRealMap c u) : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ)))
    (B : Type) [CommRing B] [Algebra ℝ B] :
    cocharacterFiltrationAlgebraPoints f m B ⊓ cocharacterFiltrationAlgebraPoints f (-m) B =
      subgroupSchemePoints G (algebraicRealPointCentralizer G (cocharacterRealMap c u)) (specOver ℝ B) := by
  let w (i : Fin n) := (u : ℝ) ^ m i
  have hw : (generalLinearRealPointHom G.X.left n f (cocharacterRealMap c u) : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal w := by simpa only [w, Units.val_zpow_eq_zpow_val] using hc
  ext x
  rw [Subgroup.mem_inf, mem_algebraicRealPointCentralizer_iff_diagonal_blocks G f _ w hw]
  let A := (generalLinearPointHom G.X.left n B f x : Matrix (Fin n) (Fin n) B)
  change A.BlockTriangular (fun i ↦ -m i) ∧ A.BlockTriangular (fun i ↦ -(-m) i) ↔
    ∀ i j, w i ≠ w j → A i j = 0
  constructor
  · rintro ⟨h₁, h₂⟩ i j hij
    have hne : m i ≠ m j := fun h ↦ hij (congrArg (fun a : ℤ ↦ (u : ℝ) ^ a) h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact h₁ (neg_lt_neg h)
    · exact h₂ (by simpa only [Pi.neg_apply, neg_neg] using h)
  · intro h
    have hne (i j : Fin n) (hij : m i ≠ m j) : w i ≠ w j :=
      fun e ↦ hij ((zpow_right_strictMono₀ hu).injective e)
    constructor
    · intro i j hij
      exact h i j (hne i j (ne_of_lt (neg_lt_neg_iff.mp hij)))
    · intro i j hij
      have hji : m j < m i := by simpa only [Pi.neg_apply, neg_neg] using hij
      exact h i j (hne i j hji.ne')

end Filtration

set_option backward.isDefEq.respectTransparency false in
/-- For a cocharacter of a stable split torus, the real weight-filtration
subgroup meets its Cartan conjugate in the real points of the cocharacter centralizer.

Blueprint: unitary_shimura.opposite_cocharacter_filtrations
-/
theorem borelThetaIntersection_cocharacterFiltration_eq_centralizer
    (G : Grp (Over S)) [IsAffine G.X.left] (P : Subobject G)
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ (P : Grp (Over S)))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (pt ⟶ G.X))
    (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hstable : ∀ x ∈ subgroupSchemePoints G P pt, θ x ∈ subgroupSchemePoints G P pt)
    [CompactSpace (cartanFixedSubgroup θ)]
    {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion f.hom.hom.left]
    (m : Fin n → ℤ) (c : 𝔾ₘ R ⟶ (P : Grp (Over S)))
    (hc : ∀ u : ℝˣ, (generalLinearRealPointHom G.X.left n f (cocharacterRealMap (c ≫ P.arrow) u) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ)))
    (u : ℝˣ) (hu : 1 < (u : ℝ)) :
    borelThetaIntersection θ (cocharacterFiltrationAlgebraPoints f m ℝ) =
      subgroupSchemePoints G (algebraicRealPointCentralizer G (cocharacterRealMap (c ≫ P.arrow) u)) pt := by
  have hinv := cartanInvolution_inverts_stable_splitTorus G P hP hT ϑ hϑ θ hreal hstable
  have he (v : ℝˣ) : cocharacterRealMap ((c ≫ P.arrow) ≫ ϑ) v = cocharacterRealMap (c ≫ P.arrow) v⁻¹ := by
    rw [map_inv]
    simp only [cocharacterRealMap_apply, Grp.comp_hom_hom, Category.assoc, hinv, ← GrpObj.comp_inv]
  have hneg (v : ℝˣ) : (generalLinearRealPointHom G.X.left n f
      (cocharacterRealMap ((c ≫ P.arrow) ≫ ϑ) v) : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal (fun i ↦ ((v ^ (-m) i : ℝˣ) : ℝ)) := by
    rw [he, hc]
    simp only [Pi.neg_apply, inv_zpow, zpow_neg]
  have hmap := cocharacterFiltrationAlgebraPoints_map_eq_of_involution f m (-m) (c ≫ P.arrow) ϑ hϑ hc hneg ℝ
  have hθ : ((yonedaGrp.map ϑ).app (op pt)).hom = θ.toMonoidHom :=
    MonoidHom.ext fun x ↦ (hreal x).symm
  rw [hθ] at hmap
  change cocharacterFiltrationAlgebraPoints f m ℝ ⊓
    (cocharacterFiltrationAlgebraPoints f m ℝ).map θ.toMonoidHom = _
  rw [hmap]
  exact inf_cocharacterFiltrationAlgebraPoints_neg_eq_centralizer f m (c ≫ P.arrow) u hu (hc u) ℝ

end Langlands.RealCoveringGroups
