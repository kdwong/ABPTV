import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointWeights

/-!
# Algebraic adjoint weights on dual-number tangent points

Scalar extension of tangent points identifies the real and imaginary parts of complex
tangent vectors. Conjugation transports these vectors with their algebraic torus weights.
The home entries are `unitary_shimura.algebraic_cartan_lie_comparison` and
`unitary_shimura.root_endpoint_and_weyl_comparisons`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj MonoidalCategory Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

section DifferentiateWeight

attribute [local instance] LieRing.ofAssociativeRing adjointWeightMinSmoothness

section AlgebraicWeight

local notation "R" => CommRingCat.of ℝ

attribute [local instance] adjointWeightPointTopology adjointWeightPointChart
  adjointWeightPointLieGroup adjointWeightAmbientAffine adjointWeightAmbientT2

variable (G T : Scheme) [G.Over (Spec R)] [IsAlgebraicGroup G (Spec R)] [Smooth (G ↘ Spec R)]
  [T.Over (Spec R)] [GrpObj (T.asOver (Spec R))] [IsAffine T] [Smooth (T ↘ Spec R)]

local notation "IG" => 𝓘(ℝ, Fin (realPointsDimension G) → ℝ)
local notation "IT" => 𝓘(ℝ, Fin (realPointsDimension T) → ℝ)

omit [IsAffine T] [Smooth (T ↘ Spec R)] in
set_option backward.isDefEq.respectTransparency false in
/-- The trivial algebraic character takes the value one at every real point. -/
theorem characterRealUnit_trivial_val (t : points ℝ T ℝ) :
    (characterRealUnit (0 : Grp.mk (T.asOver (Spec R)) ⟶ 𝔾ₘ R) t : ℝ) = 1 := by
  let A := Grp.mk (T.asOver (Spec R))
  let χ : Langlands.Tori.CharacterGroup R A := (0 : A ⟶ 𝔾ₘ R)
  rw [characterRealUnit_val]
  let b := (Scheme.ΓSpecIso (.of (LaurentPolynomial ℝ))).inv (LaurentPolynomial.T 1)
  change (Scheme.ΓSpecIso R).hom (t.left.appTop (χ.hom.hom.left.appTop b)) = 1
  have hpoint : t ≫ χ.hom.hom = Langlands.Tori.gmRealPoint 1 := by
    rw [Langlands.Tori.gmRealPoint_one]
    change t ≫ (toUnit _ ≫ η) = _
    rw [comp_toUnit_assoc]
    rfl
  have he := Langlands.Tori.gmRealPoint_appTop_eq_eval (1 : ℝˣ) b
  rw [← hpoint, Over.comp_left, Scheme.Hom.comp_appTop] at he
  exact he.trans (by simp [b, LaurentPolynomial.eval₂_T])


/-- The map on dual numbers induced by an algebra homomorphism and sending
the infinitesimal generator to `r` times the target infinitesimal generator.

Deliberately unmarked: this auxiliary homomorphism expresses scalar extension. -/
def dualNumberBaseChange {B C : Type*} [CommRing B] [CommRing C] [Algebra ℝ B] [Algebra ℝ C]
    (f : B →ₐ[ℝ] C) (r : C) : DualNumber B →ₐ[ℝ] DualNumber C :=
  DualNumber.lift ⟨((TrivSqZeroExt.inlAlgHom ℝ C C).comp f, TrivSqZeroExt.inr r),
    TrivSqZeroExt.inr_mul_inr C r r, fun _ ↦ Commute.all _ _⟩

/-- The scalar extension of a dual number preserves its constant coefficient and scales its infinitesimal coefficient after applying the algebra homomorphism. -/
theorem dualNumberBaseChange_apply {B C : Type*}
    [CommRing B] [CommRing C] [Algebra ℝ B] [Algebra ℝ C]
    (f : B →ₐ[ℝ] C) (r : C) (z : DualNumber B) :
    dualNumberBaseChange f r z = ⟨f z.fst, r * f z.snd⟩ := by
  rw [dualNumberBaseChange, DualNumber.lift_apply_apply]
  apply TrivSqZeroExt.ext <;> simp [mul_comm]

private theorem dualNumberBaseChange_comp {B C D : Type*}
    [CommRing B] [CommRing C] [CommRing D] [Algebra ℝ B] [Algebra ℝ C] [Algebra ℝ D]
    (f : B →ₐ[ℝ] C) (g : C →ₐ[ℝ] D) (r : C) (s : D) :
    (dualNumberBaseChange g s).comp (dualNumberBaseChange f r) =
      dualNumberBaseChange (g.comp f) (s * g r) := by
  apply AlgHom.ext
  intro z
  change dualNumberBaseChange g s (dualNumberBaseChange f r z) = _
  have h := congrArg (fun w : DualNumber C ↦ dualNumberBaseChange g s w)
    (dualNumberBaseChange_apply f r z)
  have h' := dualNumberBaseChange_apply g s (⟨f z.fst, r * f z.snd⟩ : DualNumber C)
  refine h.trans (h'.trans ?_)
  rw [dualNumberBaseChange_apply (g.comp f)]
  apply TrivSqZeroExt.ext
  · rfl
  · change s * g (r * f z.snd) = (s * g r) * g (f z.snd)
    rw [map_mul, mul_assoc]

private theorem dualNumberBaseChange_comp_inl {B C : Type*}
    [CommRing B] [CommRing C] [Algebra ℝ B] [Algebra ℝ C]
    (f : B →ₐ[ℝ] C) (r : C) :
    (dualNumberBaseChange f r).comp (TrivSqZeroExt.inlAlgHom ℝ B B) =
      (TrivSqZeroExt.inlAlgHom ℝ C C).comp f := by
  apply AlgHom.ext
  intro z
  change dualNumberBaseChange f r (⟨z, 0⟩ : DualNumber B) = ⟨f z, 0⟩
  refine (dualNumberBaseChange_apply f r _).trans (TrivSqZeroExt.ext rfl ?_)
  change r * f 0 = 0
  rw [map_zero, mul_zero]

set_option backward.isDefEq.respectTransparency false in
private theorem affinePoint_map_map {Y : Scheme} [Y.Over (Spec R)]
    [GrpObj (Y.asOver (Spec R))] [IsAffine Y]
    {B C D : Type} [CommRing B] [CommRing C] [CommRing D]
    [Algebra ℝ B] [Algebra ℝ C] [Algebra ℝ D]
    (f : B →ₐ[ℝ] C) (g : C →ₐ[ℝ] D) (p : points ℝ Y B) :
    points.map ℝ Y g (points.map ℝ Y f p) = points.map ℝ Y (g.comp f) p := by
  apply (pointAlgHomEquiv Y).injective
  change pointAlgHom Y (points.map ℝ Y g (points.map ℝ Y f p)) =
    pointAlgHom Y (points.map ℝ Y (g.comp f) p)
  simp only [pointAlgHom_points_map, AlgHom.comp_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem affinePoint_map_conj {Y : Scheme} [Y.Over (Spec R)]
    [GrpObj (Y.asOver (Spec R))]
    {B C : Type} [CommRing B] [CommRing C] [Algebra ℝ B] [Algebra ℝ C]
    (f : B →ₐ[ℝ] C) (p q : points ℝ Y B) :
    points.map ℝ Y f (MulAut.conj p q) = MulAut.conj (points.map ℝ Y f p) (points.map ℝ Y f q) := by
  simp only [MulAut.conj_apply, points.map, MonObj.comp_mul, GrpObj.comp_inv]

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation on a real tangent point records the value and differential of the regular function at the identity. -/
theorem pointAlgHom_realTangent_coordinates
    (X : GroupLieAlgebra IG (points ℝ G ℝ)) (a : Γ(G, ⊤)) :
    pointAlgHom G (realPointTangent G (1 : points ℝ G ℝ) X).val a =
      ⟨pointAlgHom G (1 : points ℝ G ℝ) a,
        mvfderiv IG (fun p ↦ realPointsEvaluation G p a) (1 : points ℝ G ℝ) X⟩ := by
  change pointAlgHomEquiv G ((pointAlgHomEquiv G).symm _) a = _
  rw [Equiv.apply_symm_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem realPointTangent_smul_dualNumberBaseChange
    (r : ℝ) (X : GroupLieAlgebra IG (points ℝ G ℝ)) :
    points.map ℝ G (dualNumberBaseChange (Algebra.ofId ℝ ℝ) r)
      (realPointTangent G (1 : points ℝ G ℝ) X).val =
    (realPointTangent G (1 : points ℝ G ℝ) (r • X)).val := by
  let : Algebra ℝ Γ(G, ⊤) := AlgHomPointsPresheaf.gammaAlgebra R (G.asOver (Spec R))
  apply (pointAlgHomEquiv G).injective
  apply AlgHom.ext
  intro a
  change pointAlgHom G (points.map ℝ G (dualNumberBaseChange (Algebra.ofId ℝ ℝ) r)
      (realPointTangent G (1 : points ℝ G ℝ) X).val) a =
    pointAlgHom G (realPointTangent G (1 : points ℝ G ℝ) (r • X)).val a
  rw [pointAlgHom_points_map, AlgHom.comp_apply, pointAlgHom_realTangent_coordinates,
    pointAlgHom_realTangent_coordinates, dualNumberBaseChange_apply]
  exact TrivSqZeroExt.ext (by simp) (by simp [smul_eq_mul])

set_option backward.isDefEq.respectTransparency false in
private theorem realPointTangent_lieAdjoint_dualNumber
    (p : points ℝ G ℝ) (X : GroupLieAlgebra IG (points ℝ G ℝ)) :
    MulAut.conj (points.map ℝ G (TrivSqZeroExt.inlAlgHom ℝ ℝ ℝ) p)
      (realPointTangent G (1 : points ℝ G ℝ) X).val =
    (realPointTangent G (1 : points ℝ G ℝ) (LieGroups.lieAdjoint p X)).val := by
  let f : G ⟶ G := (conjugationByRealPoint G p).left
  let : f.IsOver (Spec R) := ⟨Over.w (conjugationByRealPoint G p)⟩
  let : IsMonHom (f.asOver (Spec R)) := by
    change IsMonHom (conjugationByRealPoint G p)
    infer_instance
  have hc : (realPointsMap f : points ℝ G ℝ → points ℝ G ℝ) = MulAut.conj p :=
    funext (realPoint_comp_conjugationByRealPoint G p)
  have hd : mfderiv IG IG (realPointsMap f) (1 : points ℝ G ℝ) X =
      LieGroups.lieAdjoint p X := by
    rw [hc]
    rfl
  have h := realPointTangent_natural G f (1 : points ℝ G ℝ) X
  rw [map_one] at h
  have h' : (realPointTangent G (1 : points ℝ G ℝ) (LieGroups.lieAdjoint p X)).val =
      (realPointTangent G (1 : points ℝ G ℝ) X).val ≫ conjugationByRealPoint G p :=
    (congrArg (fun v ↦ (realPointTangent G (1 : points ℝ G ℝ) v).val) hd).symm.trans h
  rw [comp_conjugationByRealPoint] at h'
  exact h'.symm

section ComplexTangent

local instance complexTangentCoordinateAlgebra : Algebra ℝ Γ(G, ⊤) :=
  AlgHomPointsPresheaf.gammaAlgebra R (G.asOver (Spec R))

set_option backward.isDefEq.respectTransparency false in
private theorem eq_realTangent_of_evaluation
    {v w : GroupLieAlgebra IG (points ℝ G ℝ)}
    (h : ∀ a : Γ(G, ⊤), realPointTangentLieEquiv G v a = realPointTangentLieEquiv G w a) :
    v = w := by
  apply injective_realPointTangent_one G
  apply Subtype.ext
  apply (pointAlgHomEquiv G).injective
  change pointAlgHom G (realPointTangent G (1 : points ℝ G ℝ) v).val =
    pointAlgHom G (realPointTangent G (1 : points ℝ G ℝ) w).val
  apply AlgHom.ext
  intro a
  rw [pointAlgHom_realTangent_coordinates, pointAlgHom_realTangent_coordinates,
    ← realPointTangentLieEquiv_apply, ← realPointTangentLieEquiv_apply, h]

set_option backward.isDefEq.respectTransparency false in
private def realTangentPartAlgHom
    (q : points ℝ G (DualNumber ℂ))
    (hq : ∀ a : Γ(G, ⊤), (pointAlgHom G q a).fst =
      (pointAlgHom G (1 : points ℝ G ℝ) a : ℂ))
    (part : ℂ →ₗ[ℝ] ℝ) :
    Γ(G, ⊤) →ₐ[ℝ] DualNumber ℝ := by
  let ε := pointAlgHom G (1 : points ℝ G ℝ)
  let φ := pointAlgHom G q
  refine
    { toFun := fun a ↦ ⟨ε a, part (φ a).snd⟩
      map_one' := by
        apply TrivSqZeroExt.ext
        · exact map_one ε
        · simp [φ]
      map_zero' := by
        apply TrivSqZeroExt.ext
        · exact map_zero ε
        · simp [φ]
      map_mul' := by
        intro a b
        apply TrivSqZeroExt.ext
        · exact map_mul ε a b
        · change part (φ (a * b)).snd = ε a * part (φ b).snd + part (φ a).snd * ε b
          rw [map_mul]
          change part ((φ a).fst * (φ b).snd + (φ a).snd * (φ b).fst) = _
          change ∀ a, (φ a).fst = (ε a : ℂ) at hq
          rw [hq a, hq b, mul_comm (φ a).snd, map_add]
          change part (ε a • (φ b).snd) + part (ε b • (φ a).snd) = _
          rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (ε b)]
      map_add' := by
        intro a b
        apply TrivSqZeroExt.ext
        · exact map_add ε a b
        · change part (φ (a + b)).snd = part (φ a).snd + part (φ b).snd
          rw [map_add, TrivSqZeroExt.snd_add, map_add]
      commutes' := by
        intro c
        apply TrivSqZeroExt.ext
        · exact ε.commutes c
        · change part (φ (algebraMap ℝ Γ(G, ⊤) c)).snd = 0
          rw [φ.commutes]
          exact map_zero part }

set_option backward.isDefEq.respectTransparency false in
/-- A complex dual-number point with constant value the identity has unique real
and imaginary tangent vectors. The two vectors are recovered by taking the
corresponding parts of the infinitesimal coefficient of each regular function.
Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem existsUnique_real_imaginary_tangent
    (q : points ℝ G (DualNumber ℂ))
    (hq : ∀ a : Γ(G, ⊤), (pointAlgHom G q a).fst =
      (pointAlgHom G (1 : points ℝ G ℝ) a : ℂ)) :
    ∃! v : GroupLieAlgebra IG (points ℝ G ℝ) × GroupLieAlgebra IG (points ℝ G ℝ),
      ∀ a : Γ(G, ⊤), (pointAlgHom G q a).snd.re = realPointTangentLieEquiv G v.1 a ∧
        (pointAlgHom G q a).snd.im = realPointTangentLieEquiv G v.2 a := by
  have hpart (part : ℂ →ₗ[ℝ] ℝ) :
      ∃ v : GroupLieAlgebra IG (points ℝ G ℝ), ∀ a : Γ(G, ⊤),
        part (pointAlgHom G q a).snd = realPointTangentLieEquiv G v a := by
    let φ := realTangentPartAlgHom G q hq part
    let p := (pointAlgHomEquiv G).symm φ
    have hp : pointAlgHom G p = φ := (pointAlgHomEquiv G).apply_symm_apply _
    have hp₁ : points.map ℝ G (TrivSqZeroExt.fstHom ℝ ℝ ℝ) p = 1 := by
      apply (pointAlgHomEquiv G).injective
      change pointAlgHom G (points.map ℝ G (TrivSqZeroExt.fstHom ℝ ℝ ℝ) p) =
        pointAlgHom G (1 : points ℝ G ℝ)
      rw [pointAlgHom_points_map, hp]
      rfl
    obtain ⟨v, hv⟩ := surjective_realPointTangent_one G ⟨p, hp₁⟩
    have he : (realPointTangent G (1 : points ℝ G ℝ) v).val = p := congrArg Subtype.val hv
    refine ⟨v, fun a ↦ ?_⟩
    have ha := congrArg TrivSqZeroExt.snd (pointAlgHom_realTangent_coordinates G v a)
    rw [he, hp, ← realPointTangentLieEquiv_apply] at ha
    exact ha
  obtain ⟨u, hu⟩ := hpart Complex.reLm
  obtain ⟨v, hv⟩ := hpart Complex.imLm
  refine ⟨(u, v), fun a ↦ ⟨hu a, hv a⟩, ?_⟩
  intro w hw
  apply Prod.ext
  · apply eq_realTangent_of_evaluation G
    intro a
    exact ((hw a).1).symm.trans (hu a)
  · apply eq_realTangent_of_evaluation G
    intro a
    exact ((hw a).2).symm.trans (hv a)

set_option backward.isDefEq.respectTransparency false in
/-- Under conjugation by an original real group point, the real and imaginary
tangent vectors of a complex dual-number point transform by the real adjoint action.
Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem real_imaginary_tangent_conjugation
    (g : points ℝ G ℝ) (q : points ℝ G (DualNumber ℂ))
    (v w : GroupLieAlgebra IG (points ℝ G ℝ))
    (h : ∀ a : Γ(G, ⊤), (pointAlgHom G q a).snd.re = realPointTangentLieEquiv G v a ∧
      (pointAlgHom G q a).snd.im = realPointTangentLieEquiv G w a) :
    let g' := points.map ℝ G (TrivSqZeroExt.inlAlgHom ℝ ℂ ℂ)
      (points.map ℝ G (Algebra.ofId ℝ ℂ) g)
    ∀ a : Γ(G, ⊤),
      (pointAlgHom G (MulAut.conj g' q) a).snd.re =
        realPointTangentLieEquiv G (LieGroups.lieAdjoint g v) a ∧
      (pointAlgHom G (MulAut.conj g' q) a).snd.im =
        realPointTangentLieEquiv G (LieGroups.lieAdjoint g w) a := by
  dsimp only
  intro a
  have hbase : realBaseStructureMap (specOver ℝ (DualNumber ℂ)) =
      specOverHom ℝ ((TrivSqZeroExt.inlAlgHom ℝ ℂ ℂ).comp (Algebra.ofId ℝ ℂ)) :=
    Over.OverMorphism.ext rfl
  have hc : q ≫ conjugationByRealPoint G g =
      MulAut.conj (points.map ℝ G (TrivSqZeroExt.inlAlgHom ℝ ℂ ℂ)
        (points.map ℝ G (Algebra.ofId ℝ ℂ) g)) q := by
    rw [comp_conjugationByRealPoint, hbase, affinePoint_map_map]
    rfl
  rw [← hc, pointAlgHom_postcomp, realPointTangentLieEquiv_lieAdjoint,
    realPointTangentLieEquiv_lieAdjoint]
  exact h ((conjugationByRealPoint G g).left.appTop a)

set_option backward.isDefEq.respectTransparency false in
/-- If a complex tangent vector is an eigenvector for conjugation by a real
group point and the eigenvalue is real, each of its two real tangent vectors
has that eigenvalue for the real adjoint action.
Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem real_imaginary_tangent_of_real_adjoint_eigenvalue
    (g : points ℝ G ℝ) (q : points ℝ G (DualNumber ℂ))
    (v w : GroupLieAlgebra IG (points ℝ G ℝ)) (c : ℝ)
    (h : ∀ a : Γ(G, ⊤), (pointAlgHom G q a).snd.re = realPointTangentLieEquiv G v a ∧
      (pointAlgHom G q a).snd.im = realPointTangentLieEquiv G w a)
    (he :
      let g' := points.map ℝ G (TrivSqZeroExt.inlAlgHom ℝ ℂ ℂ)
        (points.map ℝ G (Algebra.ofId ℝ ℂ) g)
      MulAut.conj g' q =
        points.map ℝ G (dualNumberBaseChange (AlgHom.id ℝ ℂ) (c : ℂ)) q) :
    LieGroups.lieAdjoint g v = c • v ∧ LieGroups.lieAdjoint g w = c • w := by
  have hc := real_imaginary_tangent_conjugation G g q v w h
  dsimp only at hc he
  rw [he] at hc
  have hscale (a : Γ(G, ⊤)) :
      (pointAlgHom G
        (points.map ℝ G (dualNumberBaseChange (AlgHom.id ℝ ℂ) (c : ℂ)) q) a).snd =
        (c : ℂ) * (pointAlgHom G q a).snd := by
    rw [pointAlgHom_points_map, AlgHom.comp_apply, dualNumberBaseChange_apply]
    rfl
  constructor
  · apply eq_realTangent_of_evaluation G
    intro a
    rw [← (hc a).1, hscale, Complex.re_ofReal_mul, (h a).1,
      realPointTangentLieEquiv_apply, realPointTangentLieEquiv_apply, map_smul, smul_eq_mul]
  · apply eq_realTangent_of_evaluation G
    intro a
    rw [← (hc a).2, hscale, Complex.im_ofReal_mul, (h a).2,
      realPointTangentLieEquiv_apply, realPointTangentLieEquiv_apply, map_smul, smul_eq_mul]

end ComplexTangent

set_option backward.isDefEq.respectTransparency false in
/-- A tangent vector has algebraic adjoint weight `χ` if conjugation by each
torus point over each real algebra scales the base-changed tangent by `χ`.

Deliberately unmarked: this auxiliary predicate expresses the adjoint weight equation. -/
def IsAlgebraicAdjointWeight
    (j : T ⟶ G) [j.IsOver (Spec R)]
    (χ : Langlands.Tori.CharacterGroup R (Grp.mk (T.asOver (Spec R))))
    (X : GroupLieAlgebra IG (points ℝ G ℝ)) : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra ℝ B] (p : points ℝ T B),
    let q := (realPointTangent G (1 : points ℝ G ℝ) X).val
    MulAut.conj (points.map ℝ G (TrivSqZeroExt.inlAlgHom ℝ B B) (p ≫ j.asOver (Spec R)))
      (points.map ℝ G (dualNumberBaseChange (Algebra.ofId ℝ B) 1) q) =
    points.map ℝ G (dualNumberBaseChange (Algebra.ofId ℝ B)
      (pointAlgHom T p (Langlands.Tori.characterCoordinate R χ))) q

omit [Smooth (T ↘ Spec R)] in
set_option backward.isDefEq.respectTransparency false in
/-- A real-point adjoint weight equation is equivalent to the original algebraic
adjoint weight equation, expressed on tangent points over dual numbers over
every real algebra. -/
theorem lieAdjoint_weight_iff_dualNumber_conjugation
    (j : T ⟶ G) [j.IsOver (Spec R)] [IsMonHom (j.asOver (Spec R))]
    (hT : Langlands.Tori.IsSplitTorus ℝ (Grp.mk (T.asOver (Spec R))))
    (χ : Langlands.Tori.CharacterGroup R (Grp.mk (T.asOver (Spec R))))
    (X : GroupLieAlgebra IG (points ℝ G ℝ)) :
    (∀ t : points ℝ T ℝ, LieGroups.lieAdjoint (realPointsMap j t) X =
      (characterRealUnit χ t : ℝ) • X) ↔ IsAlgebraicAdjointWeight G T j χ X := by
  unfold IsAlgebraicAdjointWeight
  let q := (realPointTangent G (1 : points ℝ G ℝ) X).val
  let b := Langlands.Tori.characterCoordinate R χ
  let lhs {B : Type} [CommRing B] [Algebra ℝ B] (p : points ℝ T B) :=
    MulAut.conj (points.map ℝ G (TrivSqZeroExt.inlAlgHom ℝ B B) (p ≫ j.asOver (Spec R)))
      (points.map ℝ G (dualNumberBaseChange (Algebra.ofId ℝ B) 1) q)
  let rhs {B : Type} [CommRing B] [Algebra ℝ B] (p : points ℝ T B) :=
    points.map ℝ G (dualNumberBaseChange (Algebra.ofId ℝ B) (pointAlgHom T p b)) q
  have hreal (t : points ℝ T ℝ) : lhs t = rhs t ↔
      LieGroups.lieAdjoint (realPointsMap j t) X = (characterRealUnit χ t : ℝ) • X := by
    dsimp only [lhs, rhs, q]
    rw [realPointTangent_smul_dualNumberBaseChange, one_smul,
      realPointTangent_lieAdjoint_dualNumber, realPointTangent_smul_dualNumberBaseChange]
    change (realPointTangent G 1 (LieGroups.lieAdjoint (realPointsMap j t) X)).val =
      (realPointTangent G 1 (pointAlgHom T t b • X)).val ↔ _
    have hval : pointAlgHom T t b = (characterRealUnit χ t : ℝ) := (characterRealUnit_val χ t).symm
    rw [hval]
    exact ⟨fun h ↦ injective_realPointTangent_one G (Subtype.ext h),
      fun h ↦ congrArg (fun v ↦ (realPointTangent G (1 : points ℝ G ℝ) v).val) h⟩
  have hleft {B C : Type} [CommRing B] [CommRing C] [Algebra ℝ B] [Algebra ℝ C]
      (f : B →ₐ[ℝ] C) (p : points ℝ T B) :
      points.map ℝ G (dualNumberBaseChange f 1) (lhs p) = lhs (points.map ℝ T f p) := by
    dsimp only [lhs]
    rw [affinePoint_map_conj, affinePoint_map_map, affinePoint_map_map, dualNumberBaseChange_comp_inl,
      dualNumberBaseChange_comp, map_one, one_mul, Algebra.comp_ofId, ← affinePoint_map_map]
    rw [show points.map ℝ G f (p ≫ j.asOver (Spec R)) =
      points.map ℝ T f p ≫ j.asOver (Spec R) from (Category.assoc _ _ _).symm]
  have hright {B C : Type} [CommRing B] [CommRing C] [Algebra ℝ B] [Algebra ℝ C]
      (f : B →ₐ[ℝ] C) (p : points ℝ T B) :
      points.map ℝ G (dualNumberBaseChange f 1) (rhs p) = rhs (points.map ℝ T f p) := by
    dsimp only [rhs]
    rw [affinePoint_map_map, dualNumberBaseChange_comp, one_mul, Algebra.comp_ofId,
      pointAlgHom_points_map]
    rfl
  refine ⟨fun h ↦ ?_, fun h t ↦ (hreal t).1 (h ℝ t)⟩
  let A := Grp.mk (T.asOver (Spec R))
  let B := (Γ(T, ⊤) : Type)
  let : Algebra ℝ B := AlgHomPointsPresheaf.gammaAlgebra R (T.asOver (Spec R))
  let u : points ℝ T B := (pointAlgHomEquiv T).symm (AlgHom.id ℝ B)
  have hu : pointAlgHom T u = AlgHom.id ℝ B := (pointAlgHomEquiv T).apply_symm_apply _
  have hpoint {C : Type} [CommRing C] [Algebra ℝ C] (p : points ℝ T C) :
      points.map ℝ T (pointAlgHom T p) u = p := by
    apply (pointAlgHomEquiv T).injective
    change pointAlgHom T (points.map ℝ T (pointAlgHom T p) u) = pointAlgHom T p
    rw [pointAlgHom_points_map, hu, AlgHom.comp_id]
  have hU : lhs u = rhs u := by
    let : Algebra ℝ Γ(G, ⊤) := AlgHomPointsPresheaf.gammaAlgebra R (G.asOver (Spec R))
    apply (pointAlgHomEquiv G).injective
    apply AlgHom.ext
    intro a
    change pointAlgHom G (lhs u) a = pointAlgHom G (rhs u) a
    let y := pointAlgHom G (lhs u) a
    let z := pointAlgHom G (rhs u) a
    have hev (t : points ℝ T ℝ) : dualNumberBaseChange (pointAlgHom T t) 1 y =
        dualNumberBaseChange (pointAlgHom T t) 1 z := by
      let e := pointAlgHom T t
      have he : points.map ℝ G (dualNumberBaseChange e 1) (lhs u) =
          points.map ℝ G (dualNumberBaseChange e 1) (rhs u) := by
        rw [hleft, hright, hpoint]
        exact (hreal t).2 (h t)
      have he' := congrArg (fun p ↦ pointAlgHom G p a) he
      simpa only [pointAlgHom_points_map, AlgHom.comp_apply] using he'
    change y = z
    apply TrivSqZeroExt.ext
    · apply sub_eq_zero.mp
      apply Langlands.Tori.regular_eq_zero_of_eval_squareRealPoints A hT
      intro t
      have ht := congrArg TrivSqZeroExt.fst (hev (t ^ 2))
      simp only [dualNumberBaseChange_apply, TrivSqZeroExt.fst_mk] at ht
      change pointAlgHom T (t ^ 2) (y.fst - z.fst) = 0
      rw [map_sub, ht, sub_self]
    · apply sub_eq_zero.mp
      apply Langlands.Tori.regular_eq_zero_of_eval_squareRealPoints A hT
      intro t
      have ht := congrArg TrivSqZeroExt.snd (hev (t ^ 2))
      simp only [dualNumberBaseChange_apply, TrivSqZeroExt.snd_mk, one_mul] at ht
      change pointAlgHom T (t ^ 2) (y.snd - z.snd) = 0
      rw [map_sub, ht, sub_self]
  intro C _ _ p
  change lhs p = rhs p
  have hp := congrArg (points.map ℝ G (dualNumberBaseChange (pointAlgHom T p) 1)) hU
  rwa [hleft, hright, hpoint] at hp

omit [Smooth (T ↘ Spec R)] in
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- If conjugation by a complex point acts on the split torus by a real
algebraic automorphism, the real and imaginary parts of the conjugated
tangent vector have the character obtained by precomposing with the inverse
torus automorphism. At least one part is nonzero for a nonzero vector.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem exists_real_imaginary_tangent_of_complex_conj_weight
    (j : T ⟶ G) [j.IsOver (Spec R)] [IsMonHom (j.asOver (Spec R))]
    (hT : Langlands.Tori.IsSplitTorus ℝ (Grp.mk (T.asOver (Spec R))))
    (n : points ℝ G ℂ)
    (s : Grp.mk (T.asOver (Spec R)) ≅ Grp.mk (T.asOver (Spec R)))
    (hs : ∀ p : points ℝ T ℂ,
      p ≫ s.hom.hom.hom ≫ j.asOver (Spec R) = MulAut.conj n (p ≫ j.asOver (Spec R)))
    (χ : Langlands.Tori.CharacterGroup R (Grp.mk (T.asOver (Spec R))))
    (X : GroupLieAlgebra IG (points ℝ G ℝ)) (hX₀ : X ≠ 0)
    (hX : IsAlgebraicAdjointWeight G T j χ X) :
    let χ' : Langlands.Tori.CharacterGroup R (Grp.mk (T.asOver (Spec R))) := s.inv ≫ χ
    let q := (realPointTangent G (1 : points ℝ G ℝ) X).val
    let Q := MulAut.conj (points.map ℝ G (TrivSqZeroExt.inlAlgHom ℝ ℂ ℂ) n)
      (points.map ℝ G (dualNumberBaseChange (Algebra.ofId ℝ ℂ) 1) q)
    ∃ v w : GroupLieAlgebra IG (points ℝ G ℝ),
      (v ≠ 0 ∨ w ≠ 0) ∧ IsAlgebraicAdjointWeight G T j χ' v ∧
        IsAlgebraicAdjointWeight G T j χ' w ∧
        ∀ a : Γ(G, ⊤), pointAlgHom G Q a =
          ⟨(pointAlgHom G (1 : points ℝ G ℝ) a : ℂ),
            (realPointTangentLieEquiv G v a : ℂ) + (realPointTangentLieEquiv G w a : ℂ) * Complex.I⟩ := by
  intro χ' q Q
  let : Algebra ℝ Γ(G, ⊤) := AlgHomPointsPresheaf.gammaAlgebra R (G.asOver (Spec R))
  let : Algebra ℝ Γ(T, ⊤) := AlgHomPointsPresheaf.gammaAlgebra R (T.asOver (Spec R))
  let J := j.asOver (Spec R)
  let incR := Algebra.ofId ℝ ℂ
  let liftC := points.map ℝ G (TrivSqZeroExt.inlAlgHom ℝ ℂ ℂ)
  let q₀ := points.map ℝ G (dualNumberBaseChange incR 1) q
  let scale (z : ℂ) := points.map ℝ G (dualNumberBaseChange (AlgHom.id ℝ ℂ) z)
  let red := TrivSqZeroExt.fstHom ℝ ℂ ℂ
  have hconst {B : Type} [CommRing B] [Algebra ℝ B] (f : ℝ →ₐ[ℝ] B) (a : Γ(G, ⊤)) :
      pointAlgHom G (1 : points ℝ G B) a = f (pointAlgHom G (1 : points ℝ G ℝ) a) := by
    have h₁ : points.map ℝ G f (1 : points ℝ G ℝ) = 1 := MonObj.comp_one _
    rw [← h₁, pointAlgHom_points_map, AlgHom.comp_apply]
  have hqred : points.map ℝ G red q₀ = 1 := by
    have hf : red.comp (dualNumberBaseChange incR 1) =
        incR.comp (TrivSqZeroExt.fstHom ℝ ℝ ℝ) := by
      apply AlgHom.ext
      intro z
      rw [AlgHom.comp_apply, dualNumberBaseChange_apply, AlgHom.comp_apply]
      rfl
    dsimp only [q₀]
    rw [affinePoint_map_map, hf, ← affinePoint_map_map,
      (realPointTangent G (1 : points ℝ G ℝ) X).property]
    exact MonObj.comp_one _
  have hQred : points.map ℝ G red Q = 1 := by
    change points.map ℝ G red (MulAut.conj (liftC n) q₀) = 1
    rw [affinePoint_map_conj, hqred, map_one]
  have hQfst (a : Γ(G, ⊤)) : (pointAlgHom G Q a).fst =
      (pointAlgHom G (1 : points ℝ G ℝ) a : ℂ) := by
    have h := congrArg (fun p : points ℝ G ℂ ↦ pointAlgHom G p a) hQred
    rw [pointAlgHom_points_map, AlgHom.comp_apply, hconst incR] at h
    exact h
  obtain ⟨⟨v, w⟩, hvw, _⟩ := existsUnique_real_imaginary_tangent G Q hQfst
  have hQvalue (a : Γ(G, ⊤)) : pointAlgHom G Q a =
      ⟨(pointAlgHom G (1 : points ℝ G ℝ) a : ℂ),
        (realPointTangentLieEquiv G v a : ℂ) + (realPointTangentLieEquiv G w a : ℂ) * Complex.I⟩ := by
    apply TrivSqZeroExt.ext
    · exact hQfst a
    · change (pointAlgHom G Q a).snd = (realPointTangentLieEquiv G v a : ℂ) +
        (realPointTangentLieEquiv G w a : ℂ) * Complex.I
      rw [← (hvw a).1, ← (hvw a).2, Complex.re_add_im]
  have hne : v ≠ 0 ∨ w ≠ 0 := by
    by_contra! he
    have h1 : Q = 1 := by
      apply (pointAlgHomEquiv G).injective
      change pointAlgHom G Q = pointAlgHom G (1 : points ℝ G (DualNumber ℂ))
      apply AlgHom.ext
      intro a
      rw [hQvalue, hconst ((TrivSqZeroExt.inlAlgHom ℝ ℂ ℂ).comp incR), he.1, he.2]
      simp only [map_zero, Derivation.zero_apply, Complex.ofReal_zero, zero_mul, add_zero]
      rfl
    have hq1 : q₀ = 1 :=
      (MulAut.conj (liftC n)).injective (h1.trans (map_one (MulAut.conj (liftC n))).symm)
    apply hX₀
    apply eq_realTangent_of_evaluation G
    intro a
    have ha := congrArg (fun p : points ℝ G (DualNumber ℂ) ↦ (pointAlgHom G p a).snd) hq1
    change (pointAlgHom G (points.map ℝ G (dualNumberBaseChange incR 1)
      (realPointTangent G (1 : points ℝ G ℝ) X).val) a).snd =
      (pointAlgHom G (1 : points ℝ G (DualNumber ℂ)) a).snd at ha
    rw [pointAlgHom_points_map, AlgHom.comp_apply, dualNumberBaseChange_apply,
      pointAlgHom_realTangent_coordinates, ← realPointTangentLieEquiv_apply,
      hconst ((TrivSqZeroExt.inlAlgHom ℝ ℂ ℂ).comp incR)] at ha
    change 1 * (realPointTangentLieEquiv G X a : ℂ) = 0 at ha
    rw [one_mul] at ha
    simpa only [map_zero, Derivation.zero_apply] using Complex.ofReal_injective
      (ha.trans Complex.ofReal_zero.symm)
  have htorus (t : points ℝ T ℝ) :
      LieGroups.lieAdjoint (realPointsMap j t) v = (characterRealUnit χ' t : ℝ) • v ∧
        LieGroups.lieAdjoint (realPointsMap j t) w = (characterRealUnit χ' t : ℝ) • w := by
    let p := points.map ℝ T incR t
    let p' := p ≫ s.inv.hom.hom
    let z : ℂ := (characterRealUnit χ' t : ℝ)
    have hpre : p' ≫ s.hom.hom.hom = p := by
      change (p ≫ s.inv.hom.hom) ≫ s.hom.hom.hom = p
      rw [Category.assoc, ← Grp.comp_hom_hom, s.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
    have hconj : MulAut.conj n (p' ≫ J) = p ≫ J := by
      rw [← hs p', ← Category.assoc, hpre]
    have hcoord : Langlands.Tori.characterCoordinate R χ' =
        s.inv.hom.hom.left.appTop (Langlands.Tori.characterCoordinate R χ) := by
      change Langlands.Tori.characterCoordinate R (s.inv ≫ χ) = _
      rw [Langlands.Tori.characterCoordinate, Grp.comp_hom_hom, Over.comp_left,
        Scheme.Hom.comp_appTop]
      rfl
    have hz : pointAlgHom T p' (Langlands.Tori.characterCoordinate R χ) = z := by
      change pointAlgHom T (p ≫ s.inv.hom.hom) (Langlands.Tori.characterCoordinate R χ) = z
      rw [pointAlgHom_postcomp, ← hcoord]
      change pointAlgHom T (points.map ℝ T incR t) (Langlands.Tori.characterCoordinate R χ') = z
      rw [pointAlgHom_points_map, AlgHom.comp_apply]
      exact congrArg Complex.ofReal (characterRealUnit_val χ' t).symm
    have hweight : MulAut.conj (liftC (p' ≫ J)) q₀ = scale z q₀ := by
      have h := hX ℂ p'
      change MulAut.conj (liftC (p' ≫ J)) q₀ =
        points.map ℝ G (dualNumberBaseChange incR (pointAlgHom T p'
          (Langlands.Tori.characterCoordinate R χ))) q at h
      rw [hz] at h
      dsimp only [scale, q₀]
      rw [affinePoint_map_map, dualNumberBaseChange_comp, AlgHom.id_comp, AlgHom.id_apply, mul_one]
      exact h
    have hscale : scale z Q = MulAut.conj (liftC n) (scale z q₀) := by
      change scale z (MulAut.conj (liftC n) q₀) = _
      dsimp only [scale]
      rw [affinePoint_map_conj]
      congr 1
      dsimp only [liftC]
      rw [affinePoint_map_map, dualNumberBaseChange_comp_inl, AlgHom.comp_id]
    apply real_imaginary_tangent_of_real_adjoint_eigenvalue G (realPointsMap j t) Q v w _ hvw
    change MulAut.conj (liftC (points.map ℝ G incR (realPointsMap j t))) Q = scale z Q
    rw [show points.map ℝ G incR (realPointsMap j t) = p ≫ J from (Category.assoc _ _ _).symm]
    calc
      _ = MulAut.conj (liftC n) (MulAut.conj (liftC (p' ≫ J)) q₀) := by
        rw [← hconj, show liftC (MulAut.conj n (p' ≫ J)) =
          MulAut.conj (liftC n) (liftC (p' ≫ J)) from affinePoint_map_conj _ _ _]
        change MulAut.conj (MulAut.conj (liftC n) (liftC (p' ≫ J))) (MulAut.conj (liftC n) q₀) = _
        simp only [MulAut.conj_apply]
        group
      _ = _ := by rw [hweight, hscale]
  refine ⟨v, w, hne, ?_, ?_, hQvalue⟩
  · exact (lieAdjoint_weight_iff_dualNumber_conjugation G T j hT χ' v).mp (fun t ↦ (htorus t).1)
  · exact (lieAdjoint_weight_iff_dualNumber_conjugation G T j hT χ' w).mp (fun t ↦ (htorus t).2)

omit [Smooth (T ↘ Spec R)] in
set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse of the real torus automorphism induced by a complex
normalizer point acts by precomposition on the original algebraic roots.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem bijOn_algebraicAdjointRoots_of_complex_conj
    (j : T ⟶ G) [j.IsOver (Spec R)] [IsMonHom (j.asOver (Spec R))]
    (hT : Langlands.Tori.IsSplitTorus ℝ (Grp.mk (T.asOver (Spec R))))
    (n : points ℝ G ℂ)
    (s : Grp.mk (T.asOver (Spec R)) ≅ Grp.mk (T.asOver (Spec R)))
    (hs : ∀ p : points ℝ T ℂ,
      p ≫ s.hom.hom.hom ≫ j.asOver (Spec R) = MulAut.conj n (p ≫ j.asOver (Spec R))) :
    let A := Grp.mk (T.asOver (Spec R))
    let Ξ := Langlands.Tori.CharacterGroup R A
    let Φ := {χ : Ξ | χ ≠ (0 : A ⟶ 𝔾ₘ R) ∧
      ∃ X : GroupLieAlgebra IG (points ℝ G ℝ), X ≠ 0 ∧ IsAlgebraicAdjointWeight G T j χ X}
    Set.BijOn (fun χ : Ξ ↦ (s.inv ≫ χ : Ξ)) Φ Φ := by
  intro A Ξ Φ
  let J := j.asOver (Spec R)
  have hzero (u : A ⟶ A) : u ≫ (0 : A ⟶ 𝔾ₘ R) = 0 := by
    apply Grp.hom_ext
    rw [Grp.comp_hom_hom]
    exact MonObj.comp_one _
  have hmap (g : points ℝ G ℂ) (u : A ≅ A)
      (hu : ∀ p : points ℝ T ℂ, p ≫ u.hom.hom.hom ≫ J = MulAut.conj g (p ≫ J))
      (χ : Ξ) (hχ : χ ∈ Φ) : (u.inv ≫ χ : Ξ) ∈ Φ := by
    obtain ⟨hχ₀, X, hX₀, hX⟩ := hχ
    refine ⟨fun he ↦ hχ₀ ?_, ?_⟩
    · have he' := congrArg (fun k : A ⟶ 𝔾ₘ R ↦ u.hom ≫ k) he
      simpa only [← Category.assoc, u.hom_inv_id, Category.id_comp, hzero] using he'
    · obtain ⟨v, w, hne, hv, hw, _⟩ :=
        exists_real_imaginary_tangent_of_complex_conj_weight G T j hT g u hu χ X hX₀ hX
      exact hne.elim (fun h ↦ ⟨v, h, hv⟩) (fun h ↦ ⟨w, h, hw⟩)
  have hinv (p : points ℝ T ℂ) :
      p ≫ s.inv.hom.hom ≫ J = MulAut.conj n⁻¹ (p ≫ J) := by
    have he : (p ≫ s.inv.hom.hom) ≫ s.hom.hom.hom = p := by
      rw [Category.assoc, ← Grp.comp_hom_hom, s.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
    have hc := hs (p ≫ s.inv.hom.hom)
    rw [← Category.assoc, he] at hc
    apply (MulAut.conj n).injective
    rw [← Category.assoc, ← hc]
    simp only [MulAut.conj_apply]
    group
    rfl
  refine ⟨fun χ hχ ↦ hmap n s hs χ hχ, ?_, ?_⟩
  · intro χ _ ψ _ h
    have h' := congrArg (fun k : Ξ ↦ s.hom ≫ k) h
    simpa only [← Category.assoc, s.hom_inv_id, Category.id_comp] using h'
  · intro χ hχ
    refine ⟨s.hom ≫ χ, hmap n⁻¹ s.symm hinv χ hχ, ?_⟩
    change s.inv ≫ s.hom ≫ χ = χ
    rw [← Category.assoc, s.inv_hom_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- A nontrivial algebraic adjoint character of the split torus gives a
nonzero Lie bracket weight for the same vector.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem exists_bracket_eq_smul_of_algebraicAdjointRoot
    (j : T ⟶ G) [j.IsOver (Spec R)] [IsMonHom (j.asOver (Spec R))]
    (hT : Langlands.Tori.IsSplitTorus ℝ (Grp.mk (T.asOver (Spec R))))
    (χ : Langlands.Tori.CharacterGroup R (Grp.mk (T.asOver (Spec R))))
    (hχ : χ ≠ (0 : Grp.mk (T.asOver (Spec R)) ⟶ 𝔾ₘ R))
    (X : GroupLieAlgebra IG (points ℝ G ℝ))
    (hX : IsAlgebraicAdjointWeight G T j χ X) :
    ∃ (h : GroupLieAlgebra IG (points ℝ G ℝ)) (c : ℝ), c ≠ 0 ∧ ⁅h, X⁆ = c • X := by
  let A := Grp.mk (T.asOver (Spec R))
  let d (ξ : Langlands.Tori.CharacterGroup R A) :=
    mvfderiv IT (fun t : points ℝ T ℝ ↦ (characterRealUnit ξ t : ℝ)) (1 : points ℝ T ℝ)
  let χ₀ : Langlands.Tori.CharacterGroup R A := (0 : A ⟶ 𝔾ₘ R)
  have hzero : d χ₀ = 0 := by
    have he : (fun t : points ℝ T ℝ ↦ (characterRealUnit χ₀ t : ℝ)) = fun _ ↦ 1 :=
      funext (characterRealUnit_trivial_val T)
    dsimp only [d]
    rw [he, mvfderiv_const]
  have hd : d χ ≠ 0 := by
    intro he
    let : IsAffine A.X.left := inferInstanceAs (IsAffine T)
    let : Smooth (A.X.left ↘ Spec R) := inferInstanceAs (Smooth (T ↘ Spec R))
    exact hχ (characterRealValue_mvfderiv_injective A hT (he.trans hzero.symm))
  have hv : ∃ v : GroupLieAlgebra IT (points ℝ T ℝ), d χ v ≠ 0 := by
    by_contra! he
    exact hd (ContinuousLinearMap.ext he)
  obtain ⟨v, hv⟩ := hv
  have hr := (lieAdjoint_weight_iff_dualNumber_conjugation G T j hT χ X).mpr hX
  have hl := (lieAdjoint_weight_iff_lieBracket_weight G T j hT χ X).mp hr
  exact ⟨LieGroups.homLieDifferential (I := IT) (J := IG) (realPointsMap j) v, d χ v, hv, hl v⟩

end AlgebraicWeight

end DifferentiateWeight

end Langlands.RealCoveringGroups
