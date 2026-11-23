import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitLinearRootData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelFiltration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelClosedness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelRegularity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OppositeCocharacterFiltrations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanCentralizerGeometry

/-!
# The geometric Borel intersection for a stable split torus

The actual geometric Borel is identified with its ordered cocharacter filtration.
Its Cartan conjugate is the opposite filtration because the given stable split
torus is inverted. The regular exponential centralizer is the original torus.
Stability of the torus is a hypothesis, not a conclusion of this result.

Home node: `unitary_shimura.borel_cartan_comparison`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti Topology
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj
  originalCompactComponentsSmooth originalCompactComponentsTopology originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsRegularity originalCompactComponentsT2
  originalCompactComponentsFinite originalCompactComponentsAlgClosure

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)
local notation "SL₂" => RealCoveringGroup.RealSL 2
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ × ℝ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
/-- The original geometric Borel meets its Cartan transform in the real points
of a given stable split geometrically maximal torus that it contains.

Blueprint: unitary_shimura.borel_cartan_comparison
-/
theorem borelThetaIntersection_geometricBorel_eq_stable_splitTorus
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom]
    (T B : Subobject G) (hT : IsGeometricMaximalTorus ℝ ℂ G T)
    (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (hB : IsGeometricBorelSubgroup ℝ ℂ G B) (hTB : T ≤ B)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hstable : ∀ x ∈ subgroupSchemePoints G T pt, θ x ∈ subgroupSchemePoints G T pt) :
    borelThetaIntersection θ (subgroupSchemePoints G B pt) = subgroupSchemePoints G T pt := by
  classical
  let A := (T : Grp (Over S))
  let C := (B : Grp (Over S))
  let AT := subgroupSchemePoints G T pt
  let : Smooth (G.X.left ↘ S) := ‹Smooth G.X.hom›
  let : GeometricallyConnected (G.X.left ↘ S) := ‹GeometricallyConnected G.X.hom›
  let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
  let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : Smooth A.X.hom := hSplit.smooth
  let : T.arrow.hom.hom.left.IsOver S := ⟨Over.w T.arrow.hom.hom⟩
  have hinv : Function.Involutive θ := by
    intro x
    rw [hreal, hreal, Category.assoc, ← Grp.comp_hom_hom, hϑ,
      Grp.id_hom_hom, Category.comp_id]
  have hmap : AT.map θ.toMonoidHom = AT := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hstable y hy
    · intro hx
      exact ⟨θ x, hstable x hx, hinv x⟩
  have hAT : borelThetaIntersection θ AT = subgroupSchemePoints G T pt := by
    change AT ⊓ AT.map θ.toMonoidHom = AT
    rw [hmap, inf_idem]
  obtain ⟨nK, cK, hLK, hcomp, hs, hi, hK, a, hCartan, htri, eT,
      heT, ha, hab, φ, rot, f, χ, coroot, hφ, hrot, hf, hdf, _⟩ :=
    exists_original_splitLinear_root_data G T θ hT hSplit ϑ hϑ hreal hc AT hAT
  let := cK
  let := hLK
  let := hcomp
  let := hCartan
  let := htri
  obtain ⟨dθ, _, _, _, hrad⟩ :=
    exists_derived_cartanForm_posDef_of_compact_realForm G ϑ hϑ θ hreal hc
  let := hrad
  have hBclosed := isClosedSubgroupScheme_of_geometricBorel G B hB
  let : IsClosedImmersion B.arrow.hom.hom.left := hBclosed
  let : IsAffine C.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
  let : Smooth C.X.hom := (smooth_geometricallyConnected_of_geometricBorel G B hB).1
  let : GeometricallyConnected C.X.hom :=
    (smooth_geometricallyConnected_of_geometricBorel G B hB).2
  let j : (pt ⟶ A.X) →* (pt ⟶ G.X) := ((yonedaGrp.map T.arrow).app (op pt)).hom
  have hrange : (LieGroups.homLieDifferential
      (I := Chart A) (J := Chart G) j).toLinearMap.range = a.toSubmodule := by
    ext X
    constructor
    · rintro ⟨Y, rfl⟩
      exact (heT Y) ▸ (eT Y).property
    · intro hX
      obtain ⟨Y, hY⟩ := eT.surjective ⟨X, hX⟩
      exact ⟨Y, (heT Y).symm.trans (congrArg Subtype.val hY)⟩
  have hfn (α : a.root) : f α ≠ 1 := by
    intro hz
    apply (hφ α).2.1
    apply LieHom.ext
    intro Y
    obtain ⟨X, rfl⟩ := sl2TangentLieEquiv.surjective Y
    have hd := hdf α X
    rw [hz] at hd
    change mfderiv I₂ (Chart G) (fun _ : SL₂ ↦ (1 : pt ⟶ G.X)) 1 X = _ at hd
    rw [mfderiv_const] at hd
    exact hd.symm
  have hE (α : a.root) : φ α sl2E ∈ rootSpace a (α.1 : a → ℝ) :=
    weightSpace_le_genWeightSpace (Tangent G) _ (hφ α).2.2.2.1
  have hF (α : a.root) : φ α sl2F ∈ rootSpace a (-(α.1 : a → ℝ)) := by
    let τ := mulAutDifferential θ hs hi
    have hFE : φ α sl2F = -τ (φ α sl2E) := by
      have h := (hφ α).2.2.2.2.2 sl2E
      rw [sl2NegativeTranspose_E, map_neg] at h
      exact neg_eq_iff_eq_neg.mp h
    apply weightSpace_le_genWeightSpace (Tangent G) (-(α.1 : a → ℝ))
    apply (mem_weightSpace (M := Tangent G) _ _).mpr
    intro X
    have he := (mem_weightSpace (M := Tangent G) _ _).mp (hφ α).2.2.2.1 X
    change ⁅(X : Tangent G), φ α sl2E⁆ = α.1 X • φ α sl2E at he
    change ⁅(X : Tangent G), φ α sl2F⁆ = (-(α.1 : a → ℝ)) X • φ α sl2F
    calc
      ⁅(X : Tangent G), φ α sl2F⁆ = -τ ⁅-(X : Tangent G), φ α sl2E⁆ := by
        rw [hFE, lie_neg, τ.map_lie, map_neg, ha, neg_neg]
      _ = -τ ((-α.1 X) • φ α sl2E) := by rw [neg_lie, he, neg_smul]
      _ = (-(α.1 : a → ℝ)) X • φ α sl2F := by
        rw [map_smul, hFE, smul_neg]
        rfl
  obtain ⟨H, hreg, n, ρ, w, m, c, s, p, hρ, hm, hmat, hcmat, hBpts, _, _, _, _⟩ :=
    exists_geometricBorel_filtration_splitTorus_projection B T hB hBclosed hT.1 hSplit hTB
      a hrange f φ hf hfn (fun α X ↦ hdf α X) hE hF
  let := hρ
  let u : ℝˣ := Units.mk0 2 (by norm_num)
  have hu : 1 < (u : ℝ) := by norm_num [u]
  have hmeq (i k : Fin n) : m i = m k ↔ w i = w k := by
    constructor
    · intro he
      by_contra hn
      rcases lt_or_gt_of_ne hn with h | h
      · exact ((hm i k).mpr h).ne he
      · exact ((hm k i).mpr h).ne he.symm
    · intro he
      by_contra hn
      rcases lt_or_gt_of_ne hn with h | h
      · exact ((hm i k).mp h).ne he
      · exact ((hm k i).mp h).ne he.symm
  let x (i : Fin n) := (u : ℝ) ^ m i
  let y (i : Fin n) := Real.exp (w i)
  have hx : (generalLinearRealPointHom G.X.left n ρ
      (cocharacterRealMap (c ≫ T.arrow) u) : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal x := by
    simpa only [Units.val_zpow_eq_zpow_val, x] using hcmat u
  have hy : (generalLinearRealPointHom G.X.left n ρ
      (show pt ⟶ G.X from lieGroupExp (I := Chart G) (H : Tangent G)) :
        Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal y := by
    simpa only [y, one_smul, one_mul] using hmat 1
  have hxEq (i k : Fin n) : x i = x k ↔ y i = y k :=
    ((zpow_right_strictMono₀ hu).injective.eq_iff).trans
      ((hmeq i k).trans Real.exp_injective.eq_iff.symm)
  have hcent :
      subgroupSchemePoints G
          (algebraicRealPointCentralizer G (cocharacterRealMap (c ≫ T.arrow) u)) pt =
        subgroupSchemePoints G
          (algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) (H : Tangent G))) pt := by
    ext g
    rw [mem_algebraicRealPointCentralizer_iff_diagonal_blocks G ρ _ x hx ℝ g,
      mem_algebraicRealPointCentralizer_iff_diagonal_blocks G ρ _ y hy ℝ g]
    constructor
    · intro h i k hik
      exact h i k ((not_congr (hxEq i k)).mpr hik)
    · intro h i k hik
      exact h i k ((not_congr (hxEq i k)).mp hik)
  calc
    borelThetaIntersection θ (subgroupSchemePoints G B pt) =
        borelThetaIntersection θ (cocharacterFiltrationAlgebraPoints ρ m ℝ) := by rw [hBpts ℝ]
    _ = subgroupSchemePoints G
        (algebraicRealPointCentralizer G (cocharacterRealMap (c ≫ T.arrow) u)) pt :=
      borelThetaIntersection_cocharacterFiltration_eq_centralizer G T hT.1 hSplit ϑ hϑ θ
        hreal hstable ρ m c hcmat u hu
    _ = subgroupSchemePoints G
        (algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) (H : Tangent G))) pt := hcent
    _ = subgroupSchemePoints G T pt := by
      rw [algebraicRealPointCentralizer_exp_eq_splitTorus_of_regular_roots
        T hT.1 hSplit a hrange H hreg]

/-- The image of the torus differential in the given Cartan coordinates. -/
theorem torus_range_of_cartan_coordinates
    {U V L : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [LieRing L] [LieAlgebra ℝ L] (a : LieSubalgebra ℝ L)
    (d : U →ₗ[ℝ] L) (t : U ≃ₗ[ℝ] V) (c : a ≃ₗ[ℝ] V)
    (hc : ∀ x, (c.symm (t x) : L) = d x) :
    d.range = a.toSubmodule := by
  let b := t.trans c.symm
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact (hc x) ▸ (b x).property
  · intro hy
    obtain ⟨x, hx⟩ := b.surjective ⟨y, hy⟩
    exact ⟨x, (hc x).symm.trans (congrArg Subtype.val hx)⟩

/-- The specified Cartan coordinates and inducing maps are those of a
geometric Borel factorization. The projection of a Borel point to the
split torus is the finite Cartan value times the exponential of the
logarithm.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
structure IsOriginalGeometricBorelFactorization
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    (T B : Subobject G) [IsAffine (T : Grp (Over S)).X.left] [Smooth (T : Grp (Over S)).X.hom]
    (θ : MulAut (pt ⟶ G.X))
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    (Y : a) (c : a ≃ₗ[ℝ] Model (T : Grp (Over S)))
    (m : subgroupSchemePoints G B pt →*
      ↥(subgroupSchemePoints G B pt ⊓ cartanFixedSubgroup θ))
    (logA : subgroupSchemePoints G B pt →* Multiplicative (Model (T : Grp (Over S)))) : Prop where
  maximalTorus : IsGeometricMaximalTorus ℝ ℂ G T
  splitTorus : IsSplitTorus ℝ (T : Grp (Over S))
  borel : IsGeometricBorelSubgroup ℝ ℂ G B
  torus_le_borel : T ≤ B
  cartanIntersection : borelThetaIntersection θ (subgroupSchemePoints G B pt) = subgroupSchemePoints G T pt
  involution : ∃ τ : G ⟶ G, τ ≫ τ = 𝟙 G ∧
    (∀ x, θ x = x ≫ τ.hom.hom) ∧
    @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ τ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z}
  torusProjection :
    let A := (T : Grp (Over S))
    let Q := (B : Grp (Over S))
    let : IsClosedImmersion T.arrow.hom.hom.left := maximalTorus.1
    let : IsClosedImmersion B.arrow.hom.hom.left := isClosedSubgroupScheme_of_geometricBorel G B borel
    let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : IsAffine Q.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
    let : Smooth A.X.hom := splitTorus.smooth
    let : Smooth Q.X.hom := (smooth_geometricallyConnected_of_geometricBorel G B borel).1
    let i : (pt ⟶ Q.X) →* (pt ⟶ G.X) := ((yonedaGrp.map B.arrow).app (op pt)).hom
    let j : (pt ⟶ A.X) →* (pt ⟶ G.X) := ((yonedaGrp.map T.arrow).app (op pt)).hom
    let cT := LieGroups.lieAlgebraModelEquiv (I := Chart A) (G := pt ⟶ A.X)
    ∃ (s : A ⟶ Q) (p : Q ⟶ A),
      (LieGroups.homLieDifferential (I := Chart Q) (J := Chart G) i).toLinearMap.range =
        a.toSubmodule ⊔ (⨆ α : {α : a.root // 0 < α.val Y},
          (rootSpace a (α.val.val : a → ℝ)).toSubmodule) ∧
      (∀ X : Tangent A, (c.symm (cT X) : Tangent G) =
        LieGroups.homLieDifferential (I := Chart A) (J := Chart G) j X) ∧
      s ≫ B.arrow = T.arrow ∧ s ≫ p = 𝟙 A ∧
      ∀ x : pt ⟶ Q.X, (m (i.rangeRestrict x) : pt ⟶ G.X) *
        j (lieGroupExp (I := Chart A) (cT.symm (logA (i.rangeRestrict x)).toAdd)) =
          j (x ≫ p.hom.hom)

end Langlands.RealCoveringGroups
