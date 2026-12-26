import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticSchemeConnected
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticSchemeRealPoints
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointGraph
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicIsogenyCenter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticCenter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticFamilyDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixKilling
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanCenterBound

/-! # The named symplectic exclusion in corrected Lemma 5.1(1) -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open _root_.AlgebraicGeometry CategoryTheory Scheme
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.ReductiveGroups
open scoped CategoryTheory.MonObj Manifold ContDiff

local notation "RR" => CommRingCat.of ℝ
local notation "RP" G:arg => (specOver ℝ ℝ ⟶ (Grp.X G))
local notation "Chart" G:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (RP G)

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  originalCompactComponentsSmooth

local instance symplecticComparisonConnected (G : Grp (Over (Spec RR)))
    [h : GeometricallyConnected G.X.hom] :
    GeometricallyConnected (G.X.left ↘ Spec RR) := h

attribute [local instance] originalCompactComponentsCharted originalCompactComponentsLieGroup

attribute [local instance] finiteDimensionalGroupLieAlgebra

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- A splitting Cartan of type C gives an étale central isogeny from the
original algebraically simply connected real group to the standard
affine symplectic group of that rank.

Blueprint: unitary_shimura.symplectic_algebraic_isogeny
-/
theorem exists_symplectic_etale_centralIsogeny_of_hasCartanType
    (G : Grp (Over (Spec RR))) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom] [LieAlgebra.IsSimple ℝ (Tangent G)]
    (hG : IsAlgebraicallySimplyConnected ℝ G.X.left)
    {a : LieSubalgebra ℝ (Tangent G)} [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)] {r : ℕ}
    (b : (LieAlgebra.IsKilling.rootSystem a).Base)
    (hb : TauCeti.HasCartanType (LieAlgebra.IsKilling.rootSystem a) b (.C r)) :
    let H := symplecticGroupScheme ℝ r
    ∃ f : G ⟶ H,
      letI : f.hom.hom.left.IsOver (Spec RR) := ⟨Over.w f.hom.hom⟩
      letI : IsMonHom (f.hom.hom.left.asOver (Spec RR)) :=
        inferInstanceAs (IsMonHom f.hom.hom)
      Etale f.hom.hom.left ∧ IsCentralIsogeny (S := Spec RR) f.hom.hom.left := by
  let H := symplecticGroupScheme ℝ r
  let : IsAffine H.X.left := inferInstanceAs (IsAffine (symplecticGroupScheme ℝ r).X.left)
  let : Smooth H.X.hom := symplecticGroupScheme_smooth ℝ r
  let : GeometricallyConnected H.X.hom := symplecticGroupScheme_geometricallyConnected ℝ r
  let : T2Space (RP H) := realPoints_t2Space H.X.left
  obtain ⟨dG, _⟩ := exists_lieEquiv_sp_map_cartan_of_hasCartanType b hb
  obtain ⟨u⟩ := nonempty_symplecticGroupScheme_realPoints_mulHomeomorph r
  obtain ⟨dH, _⟩ := exists_symplecticLieEquiv_of_continuous_group_iso (Chart H) u
  have hc : LieAlgebra.center ℝ (Tangent H) = ⊥ := by
    apply bot_unique
    intro x hx
    have hd : dH x ∈ LieAlgebra.center ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := by
      apply (mem_maxTrivSubmodule ℝ _ _ _).mpr
      intro y
      obtain ⟨z, rfl⟩ := dH.surjective y
      have hz : ⁅z, x⁆ = 0 := (mem_maxTrivSubmodule ℝ _ _ x).mp hx z
      exact (dH.map_lie z x).symm.trans ((congrArg dH hz).trans dH.map_zero)
    rw [center_sp_eq_bot] at hd
    have hzero : dH x = 0 := by simpa using hd
    simpa using (dH.injective (hzero.trans dH.map_zero.symm))
  exact exists_etale_centralIsogeny_of_tangentLieEquiv G H hG (dG.trans dH.symm) hc

/-- The complex points of the standard real symplectic scheme of positive
rank have center of order two.

Blueprint: unitary_shimura.symplectic_algebraic_isogeny
-/
theorem natCard_center_symplecticGroupScheme_complexPoints {r : ℕ} (hr : 0 < r) :
    Nat.card (Subgroup.center (specOver ℝ ℂ ⟶ (symplecticGroupScheme ℝ r).X)) = 2 := by
  let e : (specOver ℝ ℂ ⟶ (symplecticGroupScheme ℝ r).X) ≃*
      Matrix.symplecticGroup (Fin r) ℂ := symplecticMatrixPointEquiv ℝ ℂ r
  exact (Nat.card_congr (Subgroup.centerCongr e).toEquiv).trans
    (natCard_center_symplecticGroup (⟨0, hr⟩ : Fin r))

set_option backward.isDefEq.respectTransparency false in
/-- The original real point group in type C is the standard symplectic
group if the original complex point center is finite of order at most two.

Blueprint: unitary_shimura.symplectic_algebraic_isogeny
-/
theorem nonempty_symplecticMulHomeomorph_of_hasCartanType_of_card_complexCenter_le
    (G : Grp (Over (Spec RR))) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom] [LieAlgebra.IsSimple ℝ (Tangent G)]
    (hG : IsAlgebraicallySimplyConnected ℝ G.X.left)
    {a : LieSubalgebra ℝ (Tangent G)} [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)] {r : ℕ} (hr : 0 < r)
    (b : (LieAlgebra.IsKilling.rootSystem a).Base)
    (hb : TauCeti.HasCartanType (LieAlgebra.IsKilling.rootSystem a) b (.C r))
    [Finite (Subgroup.center (specOver ℝ ℂ ⟶ G.X))]
    (hc : Nat.card (Subgroup.center (specOver ℝ ℂ ⟶ G.X)) ≤ 2) :
    Nonempty (RP G ≃ₜ* Matrix.symplecticGroup (Fin r) ℝ) := by
  let H := symplecticGroupScheme ℝ r
  let : IsAffine H.X.left := inferInstanceAs (IsAffine (symplecticGroupScheme ℝ r).X.left)
  let : Smooth H.X.hom := symplecticGroupScheme_smooth ℝ r
  obtain ⟨f, hf⟩ := exists_symplectic_etale_centralIsogeny_of_hasCartanType G hG b hb
  let f : G ⟶ H := f
  let : Etale f.hom.hom.left := hf.1
  let : Surjective f.hom.hom.left := hf.2.2.2.1
  have hcard : Nat.card (Subgroup.center (specOver ℝ ℂ ⟶ G.X)) ≤
      Nat.card (Subgroup.center (specOver ℝ ℂ ⟶ H.X)) :=
    hc.trans_eq (natCard_center_symplecticGroupScheme_complexPoints hr).symm
  let : IsIso f.hom.hom.left := isIso_of_etale_of_card_complexCenter_le G H f hcard
  obtain ⟨u⟩ := nonempty_symplecticGroupScheme_realPoints_mulHomeomorph r
  exact ⟨(realPointMulHomeomorphOfSchemeIso f).trans u⟩

end

open _root_.AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

open scoped RealGroupPoints
attribute [local instance] originalCompactComponentsAlgClosure finiteDimensionalGroupLieAlgebra

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (S ⟶ Grp.X G)

section

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]
  (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
  (θ : MulAut (S ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
  (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
    {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [T2Space E] [ConnectedSpace E]
  (C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) E)
  (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
  (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
  (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
  {r : ℕ} (hr : 0 < r)

include hϑ hθ hc hp hG hB hr

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- The type C comparison gives the named symplectic group under the
original Section 5 hypotheses.

Blueprint: unitary_shimura.original_symplectic_exclusion
-/
theorem nonempty_original_symplecticMulHomeomorph_of_antiFixed_cartan_type
    (hType : ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a (Tangent G)] [LieAlgebra.IsSimple ℝ (Tangent G)]
      (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
      (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
      (_ : ∀ x : a, mulAutDifferential θ hs hsi (x : Tangent G) = -(x : Tangent G)),
      ∃ b : (IsKilling.rootSystem a).Base,
        TauCeti.HasCartanType (IsKilling.rootSystem a) b (.C r)) :
    Nonempty ((S ⟶ G.X) ≃ₜ* Matrix.symplecticGroup (Fin r) ℝ) := by
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  have hdet : (TauCeti.DynkinType.C r).cartanMatrix.det = 2 := by
    rw [TauCeti.DynkinType.cartanMatrix_C, CartanMatrix.C_det hr]
  obtain ⟨a, ha, htri, hsl, b, hb, hfin, hcard⟩ :=
    exists_original_antiFixed_cartan_and_card_complexCenter_le_two
      G ϑ hϑ θ hθ hc C hp hG B₀ hB (.C r) hdet hType
  letI := ha
  letI := htri
  letI := hsl
  letI := hfin
  exact nonempty_symplecticMulHomeomorph_of_hasCartanType_of_card_complexCenter_le
    G hG.isAlgebraicallySimplyConnected hr b hb hcard

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- The type C comparison gives the named symplectic group under the
original Section 5 hypotheses.

Blueprint: unitary_shimura.original_symplectic_exclusion
-/
theorem nonempty_original_symplecticMulHomeomorph_of_cartan_type
    (hType : ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a (Tangent G)] [LieAlgebra.IsSimple ℝ (Tangent G)],
      ∃ b : (IsKilling.rootSystem a).Base,
        TauCeti.HasCartanType (IsKilling.rootSystem a) b (.C r)) :
    Nonempty ((S ⟶ G.X) ≃ₜ* Matrix.symplecticGroup (Fin r) ℝ) :=
  nonempty_original_symplecticMulHomeomorph_of_antiFixed_cartan_type
    G ϑ hϑ θ hθ hc C hp hG B₀ hB hr (by
      intro a _ _ _ _ _ _
      exact hType a)

end

end Langlands.RealCoveringGroups
