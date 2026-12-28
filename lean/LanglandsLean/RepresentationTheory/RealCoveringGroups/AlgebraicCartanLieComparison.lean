import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.LieRegularity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedCompactness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanFiniteness
import LieGroups.HomomorphismLieAlgebra
import Mathlib.Algebra.Lie.Abelian
import TauCeti.Geometry.Lie.InvariantVectorField.Basic

/-!
# The differential of the Cartan involution on the real split torus

The differential of the Cartan involution acts by negation on the image
of the tangent space of the original real Borel intersection at the identity.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Topology
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

/-- If a smooth map acts by inversion on the image of a subgroup inclusion,
its differential acts by negation on the tangent image. -/
theorem mfderiv_one_negates_image_of_inverts
    {E F A G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Group A] [TopologicalSpace A] [ChartedSpace E A]
    [Group G] [TopologicalSpace G] [ChartedSpace F G] [LieGroup 𝓘(ℝ, F) ∞ G]
    (j : A →* G) (hj : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ j)
    (θ : G → G) (hθ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ θ)
    (hinv : ∀ a, θ (j a) = (j a)⁻¹) (v : TangentSpace 𝓘(ℝ, E) (1 : A)) :
    mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) θ (1 : G) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) j (1 : A) v) =
      -(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) j (1 : A) v) := by
  have hcomp : θ ∘ j = (fun g : G ↦ g⁻¹) ∘ j := funext hinv
  have hj₁ := hj.mdifferentiableAt (x := (1 : A)) (by simp)
  have hleft := mfderiv_comp_apply_of_eq (1 : A)
    (hθ.mdifferentiableAt (x := (1 : G)) (by simp)) hj₁ (map_one j) v
  have hright := mfderiv_comp_apply_of_eq (1 : A)
    ((contMDiff_inv 𝓘(ℝ, F) ∞).mdifferentiableAt (x := (1 : G)) (by simp))
    hj₁ (map_one j) v
  rw [hcomp] at hleft
  exact hleft.symm.trans (hright.trans (GroupLieAlgebra.mfderiv_inv_one_apply
    (I := 𝓘(ℝ, F)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) j (1 : A) v)))

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ

local instance (G : Grp (Over (Spec R))) : G.X.left.Over (Spec R) := ⟨G.X.hom⟩
local instance (G : Grp (Over (Spec R))) : GrpObj (G.X.left.asOver (Spec R)) := G.grp
local instance (G : Grp (Over (Spec R))) : TopologicalSpace (S ⟶ G.X) :=
  realPointsTopology G.X.left

set_option backward.isDefEq.respectTransparency false in
/-- The algebraic Cartan involution acts by negation on the tangent image of the original
split torus, for compatible charts in which the subgroup inclusion and involution are smooth. -/
theorem mfderiv_neg_on_borelThetaIntersection
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [ChartedSpace F (S ⟶ G.X)] [LieGroup 𝓘(ℝ, F) ∞ (S ⟶ G.X)]
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : Langlands.Tori.IsSplitTorus ℝ (P : Grp _))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
    (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom) (B : Subgroup (S ⟶ G.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    [ChartedSpace E (borelThetaIntersection θ B)]
    (hj : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (borelThetaIntersection θ B).subtype)
    (hs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ θ) :
  let A := borelThetaIntersection θ B
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, F)
  ∀ v : TangentSpace I (1 : A),
    mfderiv J J θ (1 : S ⟶ G.X) (mfderiv I J A.subtype (1 : A) v) =
      -(mfderiv I J A.subtype (1 : A) v) := by
  let A := borelThetaIntersection θ B
  let : CompactSpace (cartanFixedSubgroup θ) :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
  have hinv := (cartanInvolution_inverts_splitCartan G P hP hT ϑ hϑ θ hθ B hA).1
  have hpoint (x : A) : θ (A.subtype x) = (A.subtype x)⁻¹ := by
    have hx : (x : S ⟶ G.X) ∈ subgroupSchemePoints G P S := hA ▸ x.property
    obtain ⟨p, hp⟩ := hx
    change p ≫ P.arrow.hom.hom = (x : S ⟶ G.X) at hp
    change θ (x : S ⟶ G.X) = (x : S ⟶ G.X)⁻¹
    rw [← hp, hθ, Category.assoc, hinv, GrpObj.comp_inv]
  exact mfderiv_one_negates_image_of_inverts A.subtype hj θ hs hpoint

set_option backward.isDefEq.respectTransparency false in
/-- The tangent Lie algebra of the original real split torus is abelian for
any Lie group structure on the original subgroup with its subspace topology. -/
theorem isLieAbelian_borelThetaIntersection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (G : Grp (Over (Spec R))) (P : Subobject G)
    (hT : Langlands.Tori.IsSplitTorus ℝ (P : Grp _))
    (θ : MulAut (S ⟶ G.X)) (B : Subgroup (S ⟶ G.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
    [ChartedSpace E (borelThetaIntersection θ B)]
    [LieGroup 𝓘(ℝ, E) ∞ (borelThetaIntersection θ B)] :
    IsLieAbelian (GroupLieAlgebra 𝓘(ℝ, E) (borelThetaIntersection θ B)) := by
  let A := borelThetaIntersection θ B
  let I := 𝓘(ℝ, E)
  let : ENat.LEInfty (minSmoothness ℝ 3) := ⟨ENat.LEInfty.minSmoothness_le_infty⟩
  let j : (S ⟶ (P : Grp _).X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (Opposite.op S)).hom
  have hrange : A = j.range := hA
  have hcomm (x y : A) : x * y = y * x := by
    apply Subtype.ext
    have hx : (x : S ⟶ G.X) ∈ j.range := hrange ▸ x.property
    have hy : (y : S ⟶ G.X) ∈ j.range := hrange ▸ y.property
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    change (x : S ⟶ G.X) * (y : S ⟶ G.X) = (y : S ⟶ G.X) * (x : S ⟶ G.X)
    rw [← hp, ← hq, ← map_mul, ← map_mul, Langlands.Tori.realPoints_mul_comm _ hT]
  let inv : A →* A :=
    { toFun := fun x ↦ x⁻¹
      map_one' := inv_one
      map_mul' := fun x y ↦ (mul_inv_rev x y).trans (hcomm y⁻¹ x⁻¹) }
  constructor
  intro v w
  have h := LieGroups.homLieDifferential_map_lie inv (contMDiff_inv I ∞) v w
  let d (u : GroupLieAlgebra I A) : GroupLieAlgebra I A :=
    mfderiv I I (fun x : A ↦ x⁻¹) 1 u
  change d ⁅v, w⁆ = ⁅d v, d w⁆ at h
  have hd (u : GroupLieAlgebra I A) : d u = -u :=
    GroupLieAlgebra.mfderiv_inv_one_apply u
  have hneg : ⁅-v, -w⁆ = ⁅v, w⁆ :=
    (neg_lie v (-w)).trans (congrArg Neg.neg (lie_neg v w) |>.trans (neg_neg _))
  rw [hd ⁅v, w⁆, hd v, hd w, hneg] at h
  have h₂ : (2 : ℝ) • ⁅v, w⁆ = 0 := by
    rw [two_smul]
    exact (congrArg (⁅v, w⁆ + ·) h.symm).trans (add_neg_cancel _)
  exact (smul_eq_zero.mp h₂).resolve_left (by norm_num)

end Langlands.RealCoveringGroups
