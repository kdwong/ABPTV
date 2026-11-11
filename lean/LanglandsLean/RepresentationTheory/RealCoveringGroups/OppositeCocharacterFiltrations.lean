import LanglandsLean.AlgebraicGroups.Tori.SplitTorusSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationAlgebraPoints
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

local instance oppositeFiltrationsOver (G : Grp (Over S)) : G.X.left.Over S := ⟨G.X.hom⟩
local instance oppositeFiltrationsGrpObj (G : Grp (Over S)) : GrpObj (G.X.left.asOver S) := G.grp
local instance oppositeFiltrationsTopology (G : Grp (Over S)) : TopologicalSpace (pt ⟶ G.X) := realPointsTopology G.X.left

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

section Exponential

open scoped ContDiff Manifold

local notation "Chart" Q:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)

local instance oppositeFiltrationsSmooth (Q : Grp (Over S)) [h : Smooth Q.X.hom] : Smooth (Q.X.left ↘ S) := h
local instance oppositeFiltrationsCharts (Q : Grp (Over S)) [IsAffine Q.X.left] [Smooth Q.X.hom] :
    ChartedSpace (Fin (realPointsDimension Q.X.left) → ℝ) (pt ⟶ Q.X) :=
  realPointsChartedSpace Q.X.left
local instance oppositeFiltrationsLieGroup (Q : Grp (Over S)) [IsAffine Q.X.left] [Smooth Q.X.hom] :
    LieGroup (Chart Q) ∞ (pt ⟶ Q.X) := realPoints_lieGroup Q.X.left
local instance oppositeFiltrationsT2 (Q : Grp (Over S)) [IsAffine Q.X.left] :
    T2Space (pt ⟶ Q.X) := realPoints_t2Space Q.X.left
local instance oppositeFiltrationsMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
/-- For a tangent vector in an involution-stable split torus, a real
cocharacter filtration meets its Cartan conjugate in the real points
of the centralizer of the exponential of that vector in the ambient group.

Blueprint: unitary_shimura.opposite_cocharacter_filtrations
-/
theorem exists_cocharacterFiltration_borelThetaIntersection_eq_exponentialCentralizer
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over S)))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (pt ⟶ G.X))
    (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hstable : ∀ x ∈ subgroupSchemePoints G P pt, θ x ∈ subgroupSchemePoints G P pt)
    [CompactSpace (cartanFixedSubgroup θ)] :
    let T := (P : Grp (Over S))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    let j : (pt ⟶ T.X) →* (pt ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op pt)).hom
    ∀ v : Tangent T,
      let H := LieGroups.homLieDifferential (I := Chart T) (J := Chart G) j v
      ∃ (n : ℕ) (f : G ⟶ GeneralLinear.groupScheme ℝ n)
        (m : Fin n → ℤ) (c : 𝔾ₘ R ⟶ T),
        IsClosedImmersion f.hom.hom.left ∧
        (∀ u : ℝˣ, (generalLinearRealPointHom G.X.left n f (cocharacterRealMap (c ≫ P.arrow) u) :
          Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ))) ∧
        borelThetaIntersection θ (cocharacterFiltrationAlgebraPoints f m ℝ) =
          subgroupSchemePoints G (algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) H)) pt := by
  dsimp only
  let T := (P : Grp (Over S))
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth T.X.hom := hT.smooth
  intro v
  let j : (pt ⟶ T.X) →* (pt ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op pt)).hom
  let H := LieGroups.homLieDifferential (I := Chart T) (J := Chart G) j v
  obtain ⟨n, f, m, c, hf, hc, hcentral⟩ :=
    exists_diagonal_cocharacter_algebraicCentralizer_exp P.arrow hT H ⟨v, rfl⟩
  let : IsClosedImmersion f.hom.hom.left := hf
  let u : ℝˣ := Units.mk0 2 (by norm_num)
  have hu : 1 < (u : ℝ) := by norm_num [u]
  refine ⟨n, f, m, c, hf, hc, ?_⟩
  rw [borelThetaIntersection_cocharacterFiltration_eq_centralizer G P hP hT
    ϑ hϑ θ hreal hstable f m c hc u hu, hcentral u hu]

end Exponential

end Langlands.RealCoveringGroups
