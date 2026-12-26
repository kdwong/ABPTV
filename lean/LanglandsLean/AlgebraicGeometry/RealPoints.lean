import LanglandsLean.AlgebraicGeometry.Points
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Hausdorff

/-!
# Regular-function topology on real points

The carrier is the existing `points ℝ G ℝ`, not a replacement point type.
Its topology is induced by evaluation of all global regular functions into
the product of copies of the usual real field. This topology is opt-in:
the module does not install a global topological-space instance.

For affine group schemes, multiplication and inversion are continuous on
this very carrier. The multiplication proof uses Mathlib's existing
`Spec.mapMulEquiv` and `WithConv` convolution group only as Hopf coordinates;
the topology is not defined by replacing real points with algebra homomorphisms.
The resulting topological group is not asserted to carry a smooth structure.

## Knowledge base

The home node is `affine_group_schemes.real_points_topology`, in
`AlgebraicGroups.AffineGroupSchemes`. Affineness is needed for separation,
but not to define the topology or its universal property. No topology on
the underlying Zariski space is transferred to the set of real points.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.AlgebraicGeometry

/-- The structure map of a real group scheme over its base. -/
@[instance_reducible]
def originalCompactComponentsOver (G : Grp (Over (Spec (.of ℝ)))) :
    G.X.left.Over (Spec (.of ℝ)) := ⟨G.X.hom⟩

variable (G : Scheme) [G.Over (Spec (.of ℝ))]
  [GrpObj (Scheme.asOver G (Spec (.of ℝ)))]

/-- Evaluation of a global regular function at an existing real point.

Blueprint: affine_group_schemes.real_points_topology
-/
def realPointsEvaluation (p : points ℝ G ℝ) (f : Γ(G, ⊤)) : ℝ :=
  (Scheme.ΓSpecIso (.of ℝ)).hom (p.left.appTop f)

/-- The weakest topology making all regular-function evaluations continuous.

Blueprint: affine_group_schemes.real_points_topology
-/
@[instance_reducible] def realPointsTopology : TopologicalSpace (points ℝ G ℝ) :=
  TopologicalSpace.induced (realPointsEvaluation G) inferInstance

attribute [local instance] realPointsTopology

/-- Every global regular function is continuous on real points.

Blueprint: affine_group_schemes.real_points_topology
-/
theorem continuous_realPointsEvaluation (f : Γ(G, ⊤)) :
    Continuous (fun p : points ℝ G ℝ ↦ realPointsEvaluation G p f) :=
  (continuous_apply f).comp
    (show @Continuous _ _ (realPointsTopology G) _ (realPointsEvaluation G) from
      continuous_induced_dom)

/-- Continuity into real points is equivalent to continuity of all evaluations.

Blueprint: affine_group_schemes.real_points_topology
-/
theorem continuous_realPoints_iff {X : Type*} [TopologicalSpace X]
    (u : X → points ℝ G ℝ) :
    Continuous u ↔ ∀ f : Γ(G, ⊤), Continuous (fun x ↦ realPointsEvaluation G (u x) f) := by
  change @Continuous _ _ _ (TopologicalSpace.induced (realPointsEvaluation G) _) u ↔ _
  rw [continuous_induced_rng, continuous_pi_iff]
  rfl

/-- On an affine group scheme, regular functions separate real points.

Blueprint: affine_group_schemes.real_points_topology
-/
theorem realPointsEvaluation_injective [IsAffine G] :
    Function.Injective (realPointsEvaluation G) := by
  intro p q hpq
  apply Over.OverMorphism.ext
  apply AlgebraicGeometry.ext_of_isAffine (Y := G)
  ext f
  apply (Scheme.ΓSpecIso (.of ℝ)).commRingCatIsoToRingEquiv.injective
  exact congrFun hpq f

/-- Affine real points with the regular-function topology form a Hausdorff space.

Blueprint: affine_group_schemes.real_points_topology
-/
theorem realPoints_t2Space [IsAffine G] : T2Space (points ℝ G ℝ) :=
  (realPointsEvaluation_injective G).isEmbedding_induced.t2Space

variable {G}
variable {H : Scheme} [H.Over (Spec (.of ℝ))]
  [GrpObj (Scheme.asOver H (Spec (.of ℝ)))]

/-- Evaluation after a scheme morphism over the base is evaluation of its
pullback of the regular function. The morphism need not preserve multiplication.

Blueprint: affine_group_schemes.real_points_topology
-/
theorem realPointsEvaluation_postcomp
    (f : Scheme.asOver G (Spec (.of ℝ)) ⟶ Scheme.asOver H (Spec (.of ℝ)))
    (p : points ℝ G ℝ) (u : Γ(H, ⊤)) :
    realPointsEvaluation H (p ≫ f) u = realPointsEvaluation G p (f.left.appTop u) := by
  simp only [realPointsEvaluation, Over.comp_left, Scheme.Hom.comp_appTop]
  rfl

/-- Any scheme morphism over the real field is continuous on real points.

Blueprint: affine_group_schemes.real_points_topology
-/
theorem continuous_realPoints_postcomp
    (f : Scheme.asOver G (Spec (.of ℝ)) ⟶ Scheme.asOver H (Spec (.of ℝ))) :
    Continuous (fun p : points ℝ G ℝ ↦ p ≫ f) := by
  apply (continuous_realPoints_iff H _).mpr
  intro u
  simpa only [realPointsEvaluation_postcomp] using
    continuous_realPointsEvaluation G (f.left.appTop u)

/-- Inversion of the existing real-points group is continuous for the
regular-function topology.

Blueprint: affine_group_schemes.real_points_topology
-/
theorem continuous_realPoints_inv : Continuous (Inv.inv : points ℝ G ℝ → points ℝ G ℝ) := by
  change Continuous (fun p : points ℝ G ℝ ↦ p ≫ GrpObj.inv)
  exact continuous_realPoints_postcomp GrpObj.inv

/-- A morphism of group schemes induces the existing Yoneda group homomorphism
on the existing real-points carriers.

Blueprint: affine_group_schemes.real_points_topology
-/
def realPointsMap (f : G ⟶ H) [f.IsOver (Spec (.of ℝ))]
    [IsMonHom (f.asOver (Spec (.of ℝ)))] : points ℝ G ℝ →* points ℝ H ℝ :=
  ((yonedaGrp.map (Grp.ofHom (f.asOver (Spec (.of ℝ))))).app (op (specOver ℝ ℝ))).hom

/-- The induced homomorphism is postcomposition of the given real point.

Blueprint: affine_group_schemes.real_points_topology
-/
theorem realPointsMap_apply (f : G ⟶ H) [f.IsOver (Spec (.of ℝ))]
    [IsMonHom (f.asOver (Spec (.of ℝ)))] (p : points ℝ G ℝ) :
    realPointsMap f p = p ≫ f.asOver (Spec (.of ℝ)) := rfl

/-- Evaluation after the induced homomorphism is evaluation of the pulled-back
regular function.

Blueprint: affine_group_schemes.real_points_topology
-/
theorem realPointsEvaluation_map (f : G ⟶ H) [f.IsOver (Spec (.of ℝ))]
    [IsMonHom (f.asOver (Spec (.of ℝ)))] (p : points ℝ G ℝ) (u : Γ(H, ⊤)) :
    realPointsEvaluation H (realPointsMap f p) u =
      realPointsEvaluation G p (f.appTop u) := by
  exact realPointsEvaluation_postcomp (f.asOver (Spec (.of ℝ))) p u

/-- Morphisms of group schemes induce continuous homomorphisms on real points.

Blueprint: affine_group_schemes.real_points_topology
-/
theorem continuous_realPointsMap (f : G ⟶ H) [f.IsOver (Spec (.of ℝ))]
    [IsMonHom (f.asOver (Spec (.of ℝ)))] : Continuous (realPointsMap f) := by
  apply (continuous_realPoints_iff H (realPointsMap f)).mpr
  intro u
  simpa only [realPointsEvaluation_map] using continuous_realPointsEvaluation G (f.appTop u)

/-- The original spectrum-point coordinate is evaluation of the corresponding global regular function on that same point. -/
theorem spec_coordinate_eq_evaluation (A : Type) [CommRing A] [HopfAlgebra ℝ A]
    (p : points ℝ (Spec (.of A)) ℝ) (a : A) :
    ((Spec.mapMulEquiv (R := ℝ) (S := A) (T := ℝ)).symm p) a =
      realPointsEvaluation (Spec (.of A)) p ((Scheme.ΓSpecIso (.of A)).inv a) := by
  obtain ⟨q, rfl⟩ := (Spec.mapMulEquiv (R := ℝ) (S := A) (T := ℝ)).surjective p
  rw [MulEquiv.symm_apply_apply]
  change q.ofConv a =
    ((Spec.map (CommRingCat.ofHom q.ofConv.toRingHom)).appTop ≫
      (Scheme.ΓSpecIso (.of ℝ)).hom) ((Scheme.ΓSpecIso (.of A)).inv a)
  rw [Scheme.ΓSpecIso_naturality]
  simp

/-- Every original spectrum-point coordinate is continuous for the existing regular-function topology. -/
theorem continuous_spec_coordinate (A : Type) [CommRing A] [HopfAlgebra ℝ A]
    (a : A) :
    Continuous (fun p : points ℝ (Spec (.of A)) ℝ ↦
      ((Spec.mapMulEquiv (R := ℝ) (S := A) (T := ℝ)).symm p) a) := by
  simpa only [spec_coordinate_eq_evaluation] using
    continuous_realPointsEvaluation (Spec (.of A)) ((Scheme.ΓSpecIso (.of A)).inv a)

set_option backward.isDefEq.respectTransparency false in
private theorem continuous_spec_tensor_evaluation (A : Type) [CommRing A]
    [HopfAlgebra ℝ A] (t : A ⊗[ℝ] A) :
    Continuous (fun pq : points ℝ (Spec (.of A)) ℝ × points ℝ (Spec (.of A)) ℝ ↦
      Algebra.TensorProduct.lift
        ((Spec.mapMulEquiv (R := ℝ) (S := A) (T := ℝ)).symm pq.1).ofConv
        ((Spec.mapMulEquiv (R := ℝ) (S := A) (T := ℝ)).symm pq.2).ofConv
        (fun _ _ ↦ Commute.all ..) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using (continuous_const (X :=
      points ℝ (Spec (.of A)) ℝ × points ℝ (Spec (.of A)) ℝ) (y := (0 : ℝ)))
  | tmul a b =>
      convert ((continuous_spec_coordinate A a).comp continuous_fst).mul
        ((continuous_spec_coordinate A b).comp continuous_snd) using 1
      funext pq
      simp only [Algebra.TensorProduct.lift_tmul]
      rfl
  | add x y hx hy =>
      convert hx.add hy using 1
      funext pq
      simp only [map_add]
      rfl

set_option backward.isDefEq.respectTransparency false in
private theorem continuous_spec_realPoints_mul (A : Type) [CommRing A] [HopfAlgebra ℝ A] :
    Continuous (fun pq : points ℝ (Spec (.of A)) ℝ × points ℝ (Spec (.of A)) ℝ ↦
      pq.1 * pq.2) := by
  apply (continuous_realPoints_iff (Spec (.of A)) _).mpr
  intro f
  have h := continuous_spec_tensor_evaluation A
    (Coalgebra.comul ((Scheme.ΓSpecIso (.of A)).hom f))
  convert h using 1
  ext pq
  have hcoord := spec_coordinate_eq_evaluation A (pq.1 * pq.2)
    ((Scheme.ΓSpecIso (.of A)).hom f)
  simp only [Iso.hom_inv_id_apply] at hcoord
  rw [← hcoord]
  calc
    _ = (((Spec.mapMulEquiv (R := ℝ) (S := A) (T := ℝ)).symm pq.1) *
        ((Spec.mapMulEquiv (R := ℝ) (S := A) (T := ℝ)).symm pq.2))
        ((Scheme.ΓSpecIso (.of A)).hom f) :=
      congrArg (fun q : WithConv (A →ₐ[ℝ] ℝ) ↦ q ((Scheme.ΓSpecIso (.of A)).hom f))
        ((Spec.mapMulEquiv (R := ℝ) (S := A) (T := ℝ)).symm.map_mul pq.1 pq.2)
    _ = _ := AlgHom.convMul_apply _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Multiplication on affine real points is jointly continuous for the
regular-function topology.

Blueprint: affine_group_schemes.real_points_topology
-/
theorem continuous_realPoints_mul [IsAffine G] :
    Continuous (fun pq : points ℝ G ℝ × points ℝ G ℝ ↦ pq.1 * pq.2) := by
  obtain ⟨A, ⟨e⟩⟩ :=
    (AlgebraicGeometry.essImage_hopfSpec
      (R := CommRingCat.of ℝ) (G := Grp.mk (Scheme.asOver G (Spec (.of ℝ))))).mpr
      (by change IsAffine G; infer_instance)
  have e' : Grp.mk ((Spec (.of A.unop)).asOver (Spec (.of ℝ))) ≅
      Grp.mk (Scheme.asOver G (Spec (.of ℝ))) := e
  let f := e'.hom.hom.hom
  let g := e'.inv.hom.hom
  have hgf : g ≫ f = 𝟙 (Scheme.asOver G (Spec (.of ℝ))) :=
    congrArg (fun h ↦ h.hom.hom) e'.inv_hom_id
  have hf := continuous_realPoints_postcomp f
  have hg := continuous_realPoints_postcomp g
  have hm := continuous_spec_realPoints_mul A.unop
  have h := hf.comp (hm.comp
    ((hg.comp continuous_fst).prodMk (hg.comp continuous_snd)))
  simpa only [Function.comp_def, MonObj.mul_comp, Category.assoc, hgf,
    Category.comp_id] using h

/-- Affine real points with the regular-function topology form a topological
group. The topology remains opt-in.

Blueprint: affine_group_schemes.real_points_topology
-/
theorem realPoints_isTopologicalGroup [IsAffine G] :
    IsTopologicalGroup (points ℝ G ℝ) where
  continuous_mul := continuous_realPoints_mul
  continuous_inv := continuous_realPoints_inv

end Langlands.AlgebraicGeometry
