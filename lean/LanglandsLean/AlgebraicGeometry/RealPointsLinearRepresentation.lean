import LanglandsLean.AlgebraicGeometry.RealPointsClosedImmersion
import LanglandsLean.AlgebraicGroups.LinearAlgebraicGroups.Embedding
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Scheme
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Units

/-!
# Faithful continuous matrix representations of the original real points

The home node is `affine_group_schemes.real_points_linear_representation`,
in `AlgebraicGroups.AffineGroupSchemes`. This is standard background
for the integration paragraph following ABPTV (4.3), p. 710.

## Conversion glossary

The original scheme, group object, `points ℝ G ℝ`, and opt-in
`realPointsTopology G` are retained. The existing Yoneda group functor
applied to the actual group-scheme morphism gives the map on points.
The target `TauCeti.GeneralLinear.groupScheme` is definitionally the
original `Examples.GLn.over` with its checked Hopf group structure.
The checked `schemePointsMulEquiv` identifies its actual points with
Mathlib's matrix general linear group. This identification agrees on
every regular coordinate with Mathlib's `Spec.mapMulEquiv`; it does
not replace the original point carrier or topology. The coordinate
comparison below is a helper for that explicit identification.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite Topology
open scoped CategoryTheory.MonObj
namespace Langlands.AlgebraicGeometry

section MatrixHom

variable (G : Scheme) [G.Over (Spec (.of ℝ))]
  [GrpObj (Scheme.asOver G (Spec (.of ℝ)))] (n : ℕ)

local instance realPointMatrixSourceTopology : TopologicalSpace (points ℝ G ℝ) :=
  realPointsTopology G

/-- The matrix representation induced by an algebraic group homomorphism on
points with values in a commutative real algebra. -/
def generalLinearPointHom (B : Type) [CommRing B] [Algebra ℝ B]
    (f : Grp.mk (Scheme.asOver G (Spec (.of ℝ))) ⟶ TauCeti.GeneralLinear.groupScheme ℝ n) :
    points ℝ G B →* Matrix.GeneralLinearGroup (Fin n) B :=
  (TauCeti.GeneralLinear.schemePointsMulEquiv n B).toMonoidHom.comp
    (((yonedaGrp.map f).app (op (specOver ℝ B))).hom)

/-- The group homomorphism on the original real points induced by an actual morphism into the general linear group scheme.

Blueprint: affine_group_schemes.real_points_linear_representation
-/
def generalLinearRealPointHom
    (f : Grp.mk (Scheme.asOver G (Spec (.of ℝ))) ⟶
      TauCeti.GeneralLinear.groupScheme ℝ n) :
    points ℝ G ℝ →* Matrix.GeneralLinearGroup (Fin n) ℝ :=
  generalLinearPointHom G n ℝ f

/-- A group-scheme closed immersion induces an injective homomorphism on
the points over each commutative real algebra. -/
theorem injective_generalLinearPointHom (B : Type) [CommRing B] [Algebra ℝ B]
    (f : Grp.mk (Scheme.asOver G (Spec (.of ℝ))) ⟶
      TauCeti.GeneralLinear.groupScheme ℝ n)
    [IsClosedImmersion f.hom.hom.left] :
    Function.Injective (generalLinearPointHom G n B f) := by
  intro p q hpq
  have h := (TauCeti.GeneralLinear.schemePointsMulEquiv n B).injective hpq
  change p ≫ f.hom.hom = q ≫ f.hom.hom at h
  apply Over.OverMorphism.ext
  apply (cancel_mono f.hom.hom.left).mp
  exact congrArg Over.Hom.left h

/-- A group-scheme closed immersion induces an injective homomorphism on the original real points.

Blueprint: affine_group_schemes.real_points_linear_representation
-/
theorem injective_generalLinearRealPointHom
    (f : Grp.mk (Scheme.asOver G (Spec (.of ℝ))) ⟶
      TauCeti.GeneralLinear.groupScheme ℝ n)
    [IsClosedImmersion f.hom.hom.left] :
    Function.Injective (generalLinearRealPointHom G n f) :=
  injective_generalLinearPointHom G n ℝ f

theorem generalLinear_point_coordinate_eq {B : Type} [CommRing B] [Algebra ℝ B]
    (p : (Spec (.of B)).asOver (Spec (.of ℝ)) ⟶
      (TauCeti.GeneralLinear.groupScheme ℝ n).X)
    (a : TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n) :
    ((TauCeti.GeneralLinear.groupSchemePointMulEquiv n B).symm p).ofConv a =
      ((Spec.mapMulEquiv (R := ℝ)
        (S := TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n) (T := B)).symm p).ofConv a := by
  rfl

local instance generalLinearRealPointTargetOver :
    ((TauCeti.GeneralLinear.groupScheme ℝ n).X.left).Over (Spec (.of ℝ)) :=
  ⟨(TauCeti.GeneralLinear.groupScheme ℝ n).X.hom⟩

local instance generalLinearRealPointTargetGrp :
    GrpObj (Scheme.asOver ((TauCeti.GeneralLinear.groupScheme ℝ n).X.left) (Spec (.of ℝ))) :=
  (TauCeti.GeneralLinear.groupScheme ℝ n).grp

local instance generalLinearRealPointTargetTopology :
    TopologicalSpace ((Spec (.of ℝ)).asOver (Spec (.of ℝ)) ⟶
      (TauCeti.GeneralLinear.groupScheme ℝ n).X) :=
  realPointsTopology (TauCeti.GeneralLinear.groupScheme ℝ n).X.left

set_option backward.isDefEq.respectTransparency false in
/-- Each matrix entry is evaluation of the same regular function over every
commutative real algebra. -/
theorem exists_evaluation_generalLinearPointHom_entry
    (f : Grp.mk (Scheme.asOver G (Spec (.of ℝ))) ⟶ TauCeti.GeneralLinear.groupScheme ℝ n)
    (i j : Fin n) :
    ∃ b : Γ(G, ⊤), ∀ (B : Type) [CommRing B] [Algebra ℝ B] (p : points ℝ G B),
      (p.left.appTop ≫ (Scheme.ΓSpecIso (.of B)).hom) b = generalLinearPointHom G n B f p i j := by
  let A := TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n
  let a : A := TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv ℝ n
    (TauCeti.GeneralLinear.coordinateRingMap ℝ n (MvPolynomial.X (i, j)))
  let u : Γ((TauCeti.GeneralLinear.groupScheme ℝ n).X.left, ⊤) :=
    (Scheme.ΓSpecIso (.of A)).inv a
  refine ⟨f.hom.hom.left.appTop u, fun B _ _ p ↦ ?_⟩
  let q : (Spec (.of B)).asOver (Spec (.of ℝ)) ⟶ (TauCeti.GeneralLinear.groupScheme ℝ n).X :=
    p ≫ f.hom.hom
  have hq : (p.left.appTop ≫ (Scheme.ΓSpecIso (.of B)).hom) (f.hom.hom.left.appTop u) =
      (q.left.appTop ≫ (Scheme.ΓSpecIso (.of B)).hom) u := by
    change _ = ((p.left ≫ f.hom.hom.left).appTop ≫ (Scheme.ΓSpecIso (.of B)).hom) u
    rw [Scheme.Hom.comp_appTop]
    rfl
  change _ = TauCeti.GeneralLinear.schemePointsMulEquiv n B q i j
  rw [hq, TauCeti.GeneralLinear.schemePointsMulEquiv_apply, generalLinear_point_coordinate_eq]
  let e := Spec.mapMulEquiv (R := ℝ) (S := A) (T := B)
  obtain ⟨v, hv⟩ := e.surjective q
  rw [← hv, e.symm_apply_apply]
  change ((Spec.map (CommRingCat.ofHom v.ofConv.toRingHom)).appTop ≫
    (Scheme.ΓSpecIso (.of B)).hom) ((Scheme.ΓSpecIso (.of A)).inv a) = v.ofConv a
  rw [Scheme.ΓSpecIso_naturality]
  simp

/-- Each matrix entry on the real points is evaluation of a regular function
on the original group. -/
theorem exists_evaluation_generalLinearRealPointHom_entry
    (f : Grp.mk (Scheme.asOver G (Spec (.of ℝ))) ⟶ TauCeti.GeneralLinear.groupScheme ℝ n)
    (i j : Fin n) :
    ∃ b : Γ(G, ⊤), ∀ p : points ℝ G ℝ,
      realPointsEvaluation G p b = generalLinearRealPointHom G n f p i j := by
  obtain ⟨b, hb⟩ := exists_evaluation_generalLinearPointHom_entry G n f i j
  exact ⟨b, hb ℝ⟩

private theorem continuous_generalLinearSchemePoints :
    Continuous (TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℝ) n ℝ) := by
  let e := TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℝ) n ℝ
  have hval : Continuous (fun p ↦ (e p : Matrix (Fin n) (Fin n) ℝ)) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    let a := TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv ℝ n
      (TauCeti.GeneralLinear.coordinateRingMap ℝ n (MvPolynomial.X (i, j)))
    apply (continuous_spec_coordinate (TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n) a).congr
    intro p
    exact (generalLinear_point_coordinate_eq n p a).symm.trans
      (TauCeti.GeneralLinear.schemePointsMulEquiv_apply n ℝ p i j).symm
  apply Units.continuous_iff.mpr
  refine ⟨hval, (hval.comp (continuous_realPoints_inv
    (G := (TauCeti.GeneralLinear.groupScheme ℝ n).X.left))).congr ?_⟩
  intro p
  exact congrArg Units.val (e.map_inv p)

open TauCeti.GeneralLinear in
private theorem continuous_generalLinearSchemePoints_symm :
    Continuous (schemePointsMulEquiv (R := ℝ) n ℝ).symm := by
  let e := schemePointsMulEquiv (R := ℝ) n ℝ
  let A := coordinateHopfAlgebra ℝ n
  let v (g : Matrix.GeneralLinearGroup (Fin n) ℝ) : A →ₐ[ℝ] ℝ :=
    ((groupSchemePointMulEquiv n ℝ).symm (e.symm g)).ofConv
  let entry (ij : Fin n × Fin n) : A :=
    coordinateHopfAlgebraAlgEquiv ℝ n (coordinateRingMap ℝ n (MvPolynomial.X ij))
  have hgen : Algebra.adjoin ℝ (Set.range entry ∪
      Set.range (fun ij ↦ HopfAlgebra.antipode ℝ (entry ij))) = ⊤ :=
    adjoin_coordinateHopfAlgebra_X_union_antipode_X ℝ n
  have hval : Continuous (fun g : Matrix.GeneralLinearGroup (Fin n) ℝ ↦
      (g : Matrix (Fin n) (Fin n) ℝ)) := Units.continuous_val
  have hinv : Continuous (fun g : Matrix.GeneralLinearGroup (Fin n) ℝ ↦
      (↑g⁻¹ : Matrix (Fin n) (Fin n) ℝ)) := Units.continuous_coe_inv
  have hv (a : A) : Continuous (fun g ↦ v g a) := by
    have ha : a ∈ Algebra.adjoin ℝ (Set.range entry ∪
        Set.range (fun ij ↦ HopfAlgebra.antipode ℝ (entry ij))) := by
      rw [hgen]
      exact Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      rcases ha with ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
      · refine (hval.matrix_elem i j).congr (fun g ↦ ?_)
        simpa only [e, v, entry, MulEquiv.apply_symm_apply] using
          schemePointsMulEquiv_apply n ℝ (e.symm g) i j
      · refine (hinv.matrix_elem i j).congr (fun g ↦ ?_)
        have he : pointsMulEquiv n ((groupSchemePointMulEquiv n ℝ).symm (e.symm g)) = g :=
          e.apply_symm_apply g
        simpa only [he, v, entry] using
          coe_inv_pointsMulEquiv_apply n ((groupSchemePointMulEquiv n ℝ).symm (e.symm g)) i j
    | algebraMap r => simpa only [AlgHom.commutes, Algebra.algebraMap_self_apply] using
        (continuous_const : Continuous (fun _ : Matrix.GeneralLinearGroup (Fin n) ℝ ↦ r))
    | add a b ha hb hca hcb => exact (hca.add hcb).congr fun g ↦ ((v g).map_add a b).symm
    | mul a b ha hb hca hcb => exact (hca.mul hcb).congr fun g ↦ ((v g).map_mul a b).symm
  apply (continuous_realPoints_iff (groupScheme ℝ n).X.left e.symm).mpr
  change ∀ a : Γ(Spec (.of A), ⊤),
    Continuous (fun g ↦ realPointsEvaluation (Spec (.of A)) (e.symm g) a)
  intro a
  let b := (Scheme.ΓSpecIso (.of A)).hom a
  refine (hv b).congr fun g ↦ ?_
  let p : points ℝ (Spec (.of A)) ℝ := e.symm g
  exact (generalLinear_point_coordinate_eq n (e.symm g) b).trans
    ((spec_coordinate_eq_evaluation A p b).trans
      (congrArg (realPointsEvaluation (Spec (.of A)) p)
        ((Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm_apply_apply a)))

open TauCeti.GeneralLinear in
/-- A coordinate function on the general linear group is continuous when
evaluated on real invertible matrices. -/
theorem continuous_generalLinear_coordinate_eval (a : coordinateHopfAlgebra ℝ n) :
    Continuous (fun g : Matrix.GeneralLinearGroup (Fin n) ℝ ↦
      ((pointsMulEquiv (R := ℝ) n).symm g).ofConv a) := by
  let e := schemePointsMulEquiv (R := ℝ) n ℝ
  have h := (continuous_spec_coordinate (coordinateHopfAlgebra ℝ n) a).comp
    (continuous_generalLinearSchemePoints_symm n)
  refine h.congr fun g ↦ ?_
  change ((Spec.mapMulEquiv (R := ℝ) (S := coordinateHopfAlgebra ℝ n) (T := ℝ)).symm
    (e.symm g)).ofConv a = _
  rw [← generalLinear_point_coordinate_eq n, schemePointsMulEquiv_symm_apply,
    MulEquiv.symm_apply_apply]

/-- The actual matrix homomorphism on the original real points is continuous for the existing regular-function topology.

Blueprint: affine_group_schemes.real_points_linear_representation
-/
theorem continuous_generalLinearRealPointHom
    (f : Grp.mk (Scheme.asOver G (Spec (.of ℝ))) ⟶
      TauCeti.GeneralLinear.groupScheme ℝ n) :
    Continuous (generalLinearRealPointHom G n f) :=
  (continuous_generalLinearSchemePoints n).comp (continuous_realPoints_postcomp
    (G := G) (H := (TauCeti.GeneralLinear.groupScheme ℝ n).X.left) f.hom.hom)

/-- A group-scheme closed immersion into the general linear group induces a closed embedding
of the original real points in the ordinary topology on invertible matrices.

Blueprint: affine_group_schemes.real_points_linear_representation
-/
theorem isClosedEmbedding_generalLinearRealPointHom
    (f : Grp.mk (Scheme.asOver G (Spec (.of ℝ))) ⟶
      TauCeti.GeneralLinear.groupScheme ℝ n)
    [hf : IsClosedImmersion f.hom.hom.left] :
    IsClosedEmbedding (generalLinearRealPointHom G n f) := by
  let e : points ℝ ((TauCeti.GeneralLinear.groupScheme ℝ n).X.left) ℝ ≃ₜ
      Matrix.GeneralLinearGroup (Fin n) ℝ :=
    { toEquiv := (TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℝ) n ℝ).toEquiv
      continuous_toFun := continuous_generalLinearSchemePoints n
      continuous_invFun := continuous_generalLinearSchemePoints_symm n }
  let q : G.asOver (Spec (.of ℝ)) ⟶
      (TauCeti.GeneralLinear.groupScheme ℝ n).X.left.asOver (Spec (.of ℝ)) := f.hom.hom
  let : IsClosedImmersion q.left := hf
  exact e.isClosedEmbedding.comp (isClosedEmbedding_realPoints_closedImmersion q)

end MatrixHom

variable (G : Scheme) [G.Over (Spec (.of ℝ))]
  [IsAlgebraicGroup G (Spec (.of ℝ))]

local instance algebraicGroupMatrixSourceTopology : TopologicalSpace (points ℝ G ℝ) :=
  realPointsTopology G

/-- Every original real algebraic group has a faithful continuous finite-dimensional matrix representation on its original real-point carrier.

Blueprint: affine_group_schemes.real_points_linear_representation
-/
theorem exists_faithful_continuous_matrixRepresentation :
    ∃ (n : ℕ) (R : points ℝ G ℝ →* Matrix.GeneralLinearGroup (Fin n) ℝ),
      Function.Injective R ∧ Continuous R := by
  obtain ⟨n, f, hf⟩ := exists_closedImmersion_generalLinear (k := ℝ) G
  exact ⟨n, generalLinearRealPointHom G n f,
    @injective_generalLinearRealPointHom G _ _ n f hf,
    continuous_generalLinearRealPointHom G n f⟩

end Langlands.AlgebraicGeometry
