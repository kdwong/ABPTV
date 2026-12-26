import TauCeti.Geometry.Lie.AutomaticSmoothness
import LanglandsLean.AlgebraicGroups.Tori.SplitTorusSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanLieComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedLieStructure

/-!
# The embedded Lie structure of the original real split torus

A closed split torus gives its original real-point subgroup the inherited topology
and an embedded Lie structure in the real-point atlas of the ambient group.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Topology
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ

local instance (G : Grp (Over (Spec R))) : G.X.left.Over (Spec R) := ⟨G.X.hom⟩
local instance (G : Grp (Over (Spec R))) : GrpObj (G.X.left.asOver (Spec R)) := G.grp
attribute [local instance] originalCompactComponentsTopology

set_option backward.isDefEq.respectTransparency false in
/-- In the ambient real-point atlas, the original Borel intersection is an embedded Lie
subgroup with abelian Lie algebra. The differential of the involution negates its tangent
image when the twisted real form is compact. -/
theorem exists_lieGroup_borelThetaIntersection
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth (G.X.left ↘ Spec R)]
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : Langlands.Tori.IsSplitTorus ℝ (P : Grp _))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
    (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom) (B : Subgroup (S ⟶ G.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z}) :
    let : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (S ⟶ G.X) :=
      realPointsChartedSpace G.X.left
    let A := borelThetaIntersection θ B
    let J := 𝓘(ℝ, Fin (realPointsDimension G.X.left) → ℝ)
    ∃ (n : ℕ) (c : ChartedSpace (Fin n → ℝ) A),
      let := c
      let I := 𝓘(ℝ, Fin n → ℝ)
      LieGroup I ∞ A ∧ IsLieAbelian (GroupLieAlgebra I A) ∧
        IsEmbedding (A.subtype : A → (S ⟶ G.X)) ∧ ContMDiff I J ∞ A.subtype ∧
        (∀ x : A, Function.Injective (mfderiv I J A.subtype x)) ∧
        ∀ v : TangentSpace I (1 : A),
          mfderiv J J θ (1 : S ⟶ G.X) (mfderiv I J A.subtype (1 : A) v) =
            -(mfderiv I J A.subtype (1 : A) v) := by
  let : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (S ⟶ G.X) :=
    realPointsChartedSpace G.X.left
  let A := borelThetaIntersection θ B
  let J := 𝓘(ℝ, Fin (realPointsDimension G.X.left) → ℝ)
  let : LieGroup J ∞ (S ⟶ G.X) := realPoints_lieGroup G.X.left
  let F (H : Subgroup (S ⟶ G.X)) : Prop :=
    ∃ (n : ℕ) (c : ChartedSpace (Fin n → ℝ) H),
      let := c
      let I := 𝓘(ℝ, Fin n → ℝ)
      LieGroup I ∞ H ∧ ContMDiff I J ∞ H.subtype ∧
        ∀ x : H, Function.Injective (mfderiv I J H.subtype x)
  let : Smooth G.X.hom := ‹Smooth (G.X.left ↘ Spec R)›
  have h : F (subgroupSchemePoints G P S) :=
    exists_lieGroup_subgroupSchemeRealPoints G P hP hT.smooth
  have hA' : F A := by
    change F (borelThetaIntersection θ B)
    rw [hA]
    exact h
  obtain ⟨n, c, hLie, hj, hinj⟩ := hA'
  let := c
  let := hLie
  let f := ϑ.hom.hom.left
  let : f.IsOver (Spec R) := ⟨Over.w ϑ.hom.hom⟩
  let : IsMonHom (f.asOver (Spec R)) := by
    change IsMonHom ϑ.hom.hom
    infer_instance
  have hs : ContMDiff J J ∞ θ := by
    rw [show (θ : (S ⟶ G.X) → (S ⟶ G.X)) = realPointsMap f from funext hθ]
    exact contMDiff_realPointsMap G.X.left f
  exact ⟨n, c, hLie, isLieAbelian_borelThetaIntersection G P hT θ B hA,
    IsEmbedding.subtypeVal, hj, hinj,
    mfderiv_neg_on_borelThetaIntersection G P hP hT ϑ hϑ θ hθ B hA hc hj hs⟩

set_option backward.isDefEq.respectTransparency false in
/-- The original Borel intersection is a smoothly embedded Lie subgroup for
every compatible finite-dimensional real Lie structure on the ambient group.

Blueprint: unitary_shimura.algebraic_cartan_lie_comparison
-/
theorem exists_lieGroup_borelThetaIntersection_prescribed
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth (G.X.left ↘ Spec R)]
    [ChartedSpace W (S ⟶ G.X)] [LieGroup 𝓘(ℝ, W) ∞ (S ⟶ G.X)]
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : Langlands.Tori.IsSplitTorus ℝ (P : Grp _))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
    (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom) (B : Subgroup (S ⟶ G.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z}) :
    let A := borelThetaIntersection θ B
    ∃ (n : ℕ) (c : ChartedSpace (Fin n → ℝ) A),
      let := c
      let I := 𝓘(ℝ, Fin n → ℝ)
      LieGroup I ∞ A ∧ IsLieAbelian (GroupLieAlgebra I A) ∧
        IsEmbedding (A.subtype : A → (S ⟶ G.X)) ∧
        ContMDiff I 𝓘(ℝ, W) ∞ A.subtype ∧
        ∀ x : A, Function.Injective (mfderiv I 𝓘(ℝ, W) A.subtype x) := by
  let A := borelThetaIntersection θ B
  let J := 𝓘(ℝ, W)
  let E := Fin (realPointsDimension G.X.left) → ℝ
  let I₀ := 𝓘(ℝ, E)
  let : ChartedSpace E (S ⟶ G.X) := realPointsChartedSpace G.X.left
  let : LieGroup I₀ ∞ (S ⟶ G.X) := realPoints_lieGroup G.X.left
  obtain ⟨n, c, hLie, hab, hemb, hj, hd, _⟩ :=
    exists_lieGroup_borelThetaIntersection G P hP hT ϑ hϑ θ hθ B hA hc
  let := c
  let := hLie
  let I := 𝓘(ℝ, Fin n → ℝ)
  let f := MonoidHom.id (S ⟶ G.X)
  have hf : ContMDiff I₀ J ∞ f :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom f continuous_id
  have hfi : ContMDiff J I₀ ∞ f :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom f continuous_id
  have hDf (p : S ⟶ G.X) : Function.Injective (mfderiv I₀ J f p) := by
    apply Function.LeftInverse.injective (g := mfderiv J I₀ f p)
    intro v
    have hv := mfderiv_comp_apply_of_eq p
      (hfi.mdifferentiableAt (x := p) (by simp))
      (hf.mdifferentiableAt (x := p) (by simp)) (show f p = p from rfl) v
    change mfderiv I₀ I₀ id p v = mfderiv J I₀ f p (mfderiv I₀ J f p v) at hv
    rw [mfderiv_id] at hv
    exact hv.symm
  refine ⟨n, c, hLie, hab, hemb, hf.comp hj, fun x u v huv ↦ ?_⟩
  have chain (w : TangentSpace I x) :
      mfderiv I J A.subtype x w =
        mfderiv I₀ J f (A.subtype x) (mfderiv I I₀ A.subtype x w) :=
    mfderiv_comp_apply_of_eq x
      (hf.mdifferentiableAt (x := A.subtype x) (by simp))
      (hj.mdifferentiableAt (x := x) (by simp)) rfl w
  rw [chain u, chain v] at huv
  exact hd x (hDf (A.subtype x) huv)

end Langlands.RealCoveringGroups
