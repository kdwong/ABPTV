import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixContractionCompactness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonCoverContractionComparison
import Mathlib.Analysis.Matrix.Normed
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelFiltration

/-!
# Original Borel contraction for a prescribed regular Cartan direction

The original regular-Cartan filtration is constructed at the prescribed
direction. Geometric Borel maximality identifies that same filtration
with the original Borel before its matrix contraction criterion is used.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

/-!
## The contraction criterion from the original faithful matrix filtration

The original exponential diagonal identity evaluates the actual original
conjugation curve and its actual inverse. The original subgroup gives
both original triangular conditions. Compactness transfers through the
same original closed real matrix embedding.
-/

section

open Topology
open scoped ContDiff Manifold Matrix.Norms.Operator NNReal

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- Derive the original subgroup contraction criterion from the original
faithful closed real matrix embedding, original exponential diagonal
identity, and original triangular-entry filtration.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem subgroup_contraction_criterion_of_original_matrix_filtration
    {E HG G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
    [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G]
    [BoundarylessManifold I G] [T2Space G]
    {n : ℕ} (R : G →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hRclosed : IsClosedEmbedding (R : G → (Matrix (Fin n) (Fin n) ℝ)ˣ))
    (H : GroupLieAlgebra I G) (w : Fin n → ℝ)
    (hexp : ∀ t : ℝ, (R (lieGroupExp (I := I) (t • H)) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ Real.exp (t * w i)))
    (B : Subgroup G)
    (hB : ∀ g : G, g ∈ B ↔
      ∀ i j, w i < w j → (R g : Matrix (Fin n) (Fin n) ℝ) i j = 0) :
    ∀ g : G, g ∈ B ↔ IsCompact (closure (Set.range (fun t : ℝ≥0 ↦
      lieGroupExp (I := I) (-((t : ℝ) • H)) * g *
        lieGroupExp (I := I) ((t : ℝ) • H)))) := by
  let M := Matrix (Fin n) (Fin n) ℝ
  let γ (g : G) (t : ℝ≥0) :=
    lieGroupExp (I := I) (-((t : ℝ) • H)) * g *
      lieGroupExp (I := I) ((t : ℝ) • H)
  let Γ (g : G) (t : ℝ≥0) := R (γ g t)
  have hentry (g : G) (t : ℝ≥0) (i j : Fin n) :
      (Γ g t : M) i j =
        Real.exp ((t : ℝ) * (w j - w i)) * (R g : M) i j := by
    have hneg : (R (lieGroupExp (I := I) (-((t : ℝ) • H))) : M) =
        Matrix.diagonal (fun i ↦ Real.exp (-((t : ℝ) * w i))) := by
      simpa only [neg_smul, neg_mul] using hexp (-(t : ℝ))
    change (R (lieGroupExp (I := I) (-((t : ℝ) • H)) * g *
      lieGroupExp (I := I) ((t : ℝ) • H)) : M) i j = _
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hneg, hexp,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    calc
      Real.exp (-((t : ℝ) * w i)) * (R g : M) i j *
          Real.exp ((t : ℝ) * w j) =
        (Real.exp (-((t : ℝ) * w i)) * Real.exp ((t : ℝ) * w j)) *
          (R g : M) i j := by ring
      _ = Real.exp ((t : ℝ) * (w j - w i)) * (R g : M) i j := by
        rw [← Real.exp_add]
        congr 2
        ring
  have hΓinv (g : G) (t : ℝ≥0) : (Γ g t)⁻¹ = Γ g⁻¹ t := by
    simp only [Γ, γ, lieGroupExp_neg, map_mul, map_inv, mul_inv_rev, inv_inv,
      mul_assoc]
  have hentryInv (g : G) (t : ℝ≥0) (i j : Fin n) :
      (↑((Γ g t)⁻¹) : M) i j =
        Real.exp ((t : ℝ) * (w j - w i)) * (↑((R g)⁻¹) : M) i j := by
    rw [hΓinv, hentry, map_inv]
  have hcompact (g : G) : IsCompact (closure (Set.range (Γ g))) ↔
      IsCompact (closure (Set.range (γ g))) :=
    isCompact_closure_range_comp_iff_of_isProperMap R hRclosed.isProperMap (γ g)
  intro g
  constructor
  · intro hg
    have htri := (hB g).mp hg
    have htriInv : ∀ i j, w i < w j → (↑((R g)⁻¹) : M) i j = 0 := by
      simpa only [map_inv] using (hB g⁻¹).mp (B.inv_mem hg)
    exact (hcompact g).mp
      (matrixContraction_closure_compact_of_triangular_entries w (R g) (Γ g)
        (hentry g) (hentryInv g) htri htriInv)
  · intro hg
    apply (hB g).mpr
    exact triangular_entries_of_matrixContraction_compact_closure w (R g) (Γ g)
      (hentry g) ((hcompact g).mpr hg)

end

/-!
## The original geometric Borel filtration and its contraction criterion

The same original algebraic matrix immersion, original filtration
weights, original real exponential weights and original point-subgroup
identity supply every hypothesis of the original contraction theorem.
-/

section

open _root_.AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti Topology
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator NNReal

open scoped RealGroupPoints
attribute [local instance] finiteDimensionalGroupLieAlgebra

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The retained original geometric filtration witnesses derive the
original Borel contraction criterion. Its original closed algebraic
matrix immersion supplies the required closed embedding on real points.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem geometricBorel_contraction_criterion_of_original_filtration
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    (B : Subobject G) {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n)
    [IsClosedImmersion f.hom.hom.left]
    (m : Fin n → ℤ) (w : Fin n → ℝ) (H : Tangent G)
    (horder : ∀ i j, m i < m j ↔ w i < w j)
    (hexp : ∀ t : ℝ, (generalLinearRealPointHom G.X.left n f
      (show pt ⟶ G.X from lieGroupExp (I := Chart G) (t • H)) : Matrix (Fin n) (Fin n) ℝ) =
        Matrix.diagonal (fun i ↦ Real.exp (t * w i)))
    (hpoints : subgroupSchemePoints G B pt = cocharacterFiltrationAlgebraPoints f m ℝ) :
    ∀ g : pt ⟶ G.X, g ∈ subgroupSchemePoints G B pt ↔
      IsCompact (closure (Set.range (fun t : ℝ≥0 ↦
        lieGroupExp (I := Chart G) (-((t : ℝ) • H)) * g *
          lieGroupExp (I := Chart G) ((t : ℝ) • H)))) := by
  let : CompleteSpace (Model G) := FiniteDimensional.complete ℝ (Model G)
  let R : (pt ⟶ G.X) →* (Matrix (Fin n) (Fin n) ℝ)ˣ :=
    generalLinearRealPointHom G.X.left n f
  have hclosed : IsClosedEmbedding (R : (pt ⟶ G.X) →
      (Matrix (Fin n) (Fin n) ℝ)ˣ) :=
    isClosedEmbedding_generalLinearRealPointHom G.X.left n f
  have hB (g : pt ⟶ G.X) : g ∈ subgroupSchemePoints G B pt ↔
      ∀ i j, w i < w j → (R g : Matrix (Fin n) (Fin n) ℝ) i j = 0 := by
    rw [hpoints]
    change (R g : Matrix (Fin n) (Fin n) ℝ).BlockTriangular (fun i ↦ -m i) ↔ _
    constructor
    · intro h i j hij
      exact h (neg_lt_neg ((horder i j).mpr hij))
    · intro h i j hij
      exact h i j ((horder i j).mp (neg_lt_neg_iff.mp hij))
  exact subgroup_contraction_criterion_of_original_matrix_filtration
    (Chart G) R hclosed H w hexp (subgroupSchemePoints G B pt) hB

end

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite TauCeti
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator NNReal

open scoped RealGroupPoints
attribute [local instance] finiteDimensionalGroupLieAlgebra originalCompactComponentsAlgClosure

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- The original geometric Borel has the original contraction criterion
for every prescribed regular direction with the original positive-root
Lie image. The original matrix filtration is derived in the proof.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem geometricBorel_contraction_criterion_of_positiveRootImage
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom]
    (B T : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (hBclosed : IsClosedSubgroupScheme G B)
    [Smooth (B : Grp (Over S)).X.hom]
    [GeometricallyConnected (B : Grp (Over S)).X.hom]
    (hT : IsClosedSubgroupScheme G T) (hSplit : IsSplitTorus ℝ (T : Grp (Over S))) :
    let A := (T : Grp (Over S))
    let C := (B : Grp (Over S))
    let : IsClosedImmersion T.arrow.hom.hom.left := hT
    let : IsClosedImmersion B.arrow.hom.hom.left := hBclosed
    let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : IsAffine C.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
    let : Smooth A.X.hom := hSplit.smooth
    ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a (Tangent G)],
      (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
        (show (pt ⟶ A.X) →* (pt ⟶ G.X) from
          ((yonedaGrp.map T.arrow).app (op pt)).hom)).toLinearMap.range = a.toSubmodule →
    ∀ H : a, (∀ α : a.root, α.1 H ≠ 0) →
      (LieGroups.homLieDifferential (I := Chart C) (J := Chart G)
        (show (pt ⟶ C.X) →* (pt ⟶ G.X) from
          ((yonedaGrp.map B.arrow).app (op pt)).hom)).toLinearMap.range ≤
        a.toSubmodule ⊔ (⨆ α : {α : a.root // 0 < α.1 H},
          (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) →
    ∀ g : pt ⟶ G.X, g ∈ subgroupSchemePoints G B pt ↔
      IsCompact (closure (Set.range (fun t : ℝ≥0 ↦
        lieGroupExp (I := Chart G) (-((t : ℝ) • (H : Tangent G))) * g *
          lieGroupExp (I := Chart G) ((t : ℝ) • (H : Tangent G))))) := by
  dsimp only
  let A := (T : Grp (Over S))
  let C := (B : Grp (Over S))
  let : IsClosedImmersion T.arrow.hom.hom.left := hT
  let : IsClosedImmersion B.arrow.hom.hom.left := hBclosed
  let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : IsAffine C.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
  let : Smooth A.X.hom := hSplit.smooth
  intro a _ _ ha H hreg hBpos
  obtain ⟨n, R, w, m, c, P, s, p, hR, hm, hmat, hc, hP, hpoints,
      hs, hsp, hr, hsm, hconn, hsolv⟩ :=
    exists_regularCartan_filtration_splitTorus_projection T hT hSplit a ha H hreg
  let : IsClosedImmersion R.hom.hom.left := hR
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsAffine (P : Grp (Over S)).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (P : Grp (Over S)).X.hom := hsm
  let : GeometricallyConnected (P : Grp (Over S)).X.hom := hconn
  let U := equalizerSubobject (p ≫ s) (0 : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))
  let : IsClosedImmersion U.arrow.hom.hom.left :=
    (cocharacterFiltrationScheme_specializationKernel R m P hP hpoints (p ≫ s) hr).1
  let : IsAffine (U : Grp (Over S)).X.left := isAffine_of_isAffineHom U.arrow.hom.hom.left
  let : Smooth (U : Grp (Over S)).X.hom :=
    specializationKernel_smooth R m P hP hpoints (p ≫ s) hr
  have hPimage := filtration_realDifferential_range_eq_cartan_sup_positiveRootSpaces
    a H R m w hm hmat P hP hpoints T.arrow s p hsp hs ha hr U rfl
  have hBP : B ≤ P := by
    apply subgroupScheme_le_of_realDifferential_range_le B P hP
    rw [hPimage]
    exact hBpos
  have heq : B = P := eq_geometricBorel_of_le_of_isSolvable_complexPoints
    G B P hB hBclosed hP (hsolv ℂ) hBP
  have hpointsB : subgroupSchemePoints G B pt = cocharacterFiltrationAlgebraPoints R m ℝ := by
    rw [heq]
    exact hpoints ℝ
  exact geometricBorel_contraction_criterion_of_original_filtration
    B R m w (H : Tangent G) hm hmat hpointsB

end Langlands.RealCoveringGroups
