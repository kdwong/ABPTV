import LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterPolynomialPowers

/-!
# Cocharacter conjugation and specialization over real algebras

The home entry is `unitary_shimura.cocharacter_conjugation`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped BigOperators CategoryTheory.MonObj

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R


attribute [local instance] filtrationAlgebraOver filtrationAlgebraGrpObj

private def laurentScalarEvaluation (B : Type) [CommRing B] [Algebra ℝ B]
    (u : ℝˣ) : LaurentPolynomial B →ₐ[ℝ] B where
  toRingHom := LaurentPolynomial.eval₂ (RingHom.id B) (Units.map (algebraMap ℝ B).toMonoidHom u)
  commutes' r := by
    change LaurentPolynomial.eval₂ (RingHom.id B) _ (LaurentPolynomial.C (algebraMap ℝ B r)) = _
    rw [LaurentPolynomial.eval₂_C, RingHom.id_apply]

private theorem laurentScalarEvaluation_toLaurent {B : Type} [CommRing B] [Algebra ℝ B]
    (u : ℝˣ) (p : Polynomial B) :
    laurentScalarEvaluation B u (Polynomial.toLaurent p) = p.eval (algebraMap ℝ B (u : ℝ)) := by
  change LaurentPolynomial.eval₂ (RingHom.id B) _ (Polynomial.toLaurent p) = _
  rw [LaurentPolynomial.eval₂_toLaurent, Polynomial.eval₂_id]
  rfl

private theorem laurent_eq_of_scalarEvaluations {B : Type} [CommRing B] [Algebra ℝ B]
    {p q : LaurentPolynomial B}
    (h : ∀ u : ℝˣ, 0 < (u : ℝ) → laurentScalarEvaluation B u p = laurentScalarEvaluation B u q) :
    p = q := by
  obtain ⟨k, a, ha⟩ := (p - q).exists_T_pow
  have hz : a = 0 := by
    apply polynomial_eq_zero_of_eval_real_scalars a (Set.Ioi 0) (Set.Ioi_infinite 0)
    intro t ht
    let u : ℝˣ := Units.mk0 t (ne_of_gt ht)
    change a.eval (algebraMap ℝ B (u : ℝ)) = 0
    rw [← laurentScalarEvaluation_toLaurent u, ha, map_mul, map_sub, h u ht, sub_self, zero_mul]
  apply sub_eq_zero.mp
  have hu : IsUnit (LaurentPolynomial.T (k : ℤ) : LaurentPolynomial B) :=
    LaurentPolynomial.isUnit_T _
  apply hu.mul_right_cancel
  rw [← ha, hz, map_zero, zero_mul]

private def laurentParameter (B : Type) [CommRing B] [Algebra ℝ B] :
    specOver ℝ (LaurentPolynomial B) ⟶ multiplicativeGroup R :=
  specOverHom ℝ (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId ℝ B))

private theorem laurentParameter_at_realUnit (B : Type) [CommRing B] [Algebra ℝ B] (u : ℝˣ) :
    specOverHom ℝ (laurentScalarEvaluation B u) ≫ laurentParameter B =
      specOverHom ℝ (Algebra.ofId ℝ B) ≫ gmRealPoint u := by
  apply Over.OverMorphism.ext
  let a := AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId ℝ B)
  change Spec.map (CommRingCat.ofHom (laurentScalarEvaluation B u).toRingHom) ≫
    Spec.map (CommRingCat.ofHom a.toRingHom) =
    Spec.map (CommRingCat.ofHom (algebraMap ℝ B)) ≫
      Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ (RingHom.id ℝ) u))
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply RingHom.ext
  intro p
  change laurentScalarEvaluation B u (a p) =
    algebraMap ℝ B (LaurentPolynomial.eval₂ (RingHom.id ℝ) u p)
  induction p using AddMonoidAlgebra.induction_on with
  | of k =>
    change laurentScalarEvaluation B u (a (AddMonoidAlgebra.single k 1)) =
      algebraMap ℝ B (LaurentPolynomial.eval₂ (RingHom.id ℝ) u (AddMonoidAlgebra.single k 1))
    dsimp only [a]
    rw [AddMonoidAlgebra.mapAlgHom_single, map_one]
    simp only [LaurentPolynomial.single_eq_C_mul_T]
    change LaurentPolynomial.eval₂ (RingHom.id B) _ _ = _
    simp only [LaurentPolynomial.eval₂_C_mul_T, RingHom.id_apply, one_mul]
    exact (congrArg Units.val (map_zpow (Units.map (algebraMap ℝ B).toMonoidHom) u k)).symm
  | add p q hp hq => simp only [map_add, hp, hq]
  | smul r p hp =>
    rw [Algebra.smul_def, map_mul, map_mul, hp, AlgHom.commutes, AlgHom.commutes, map_mul,
      LaurentPolynomial.algebraMap_apply, LaurentPolynomial.eval₂_C, RingHom.id_apply,
      map_mul, Algebra.algebraMap_self_apply]

variable {G : Grp (Over S)} {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n)
  (m : Fin n → ℤ) (B : Type) [CommRing B] [Algebra ℝ B]

/-- The subgroup of original points over a real algebra preserving the
cocharacter weight filtration.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
def cocharacterFiltrationAlgebraPoints : Subgroup (specOver ℝ B ⟶ G.X) :=
  (cocharacterMatrixStabilizer (B := B) m).comap (generalLinearPointHom G.X.left n B f)

private def cocharacterFiltrationAlgebraMatrixHom :
    cocharacterFiltrationAlgebraPoints f m B →* cocharacterMatrixStabilizer (B := B) m where
  toFun g := ⟨generalLinearPointHom G.X.left n B f g.val, g.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ g.val h.val)

private def cocharacterFiltrationAlgebraPolynomial :
    cocharacterFiltrationAlgebraPoints f m B →* Matrix.GeneralLinearGroup (Fin n) (Polynomial B) :=
  (cocharacterConjugationFamily m).comp (cocharacterFiltrationAlgebraMatrixHom f m B)

section BaseChange

variable {D : Type} [CommRing D] [Algebra ℝ D] (a : B →ₐ[ℝ] D)

/-- An algebra homomorphism maps the original points preserving the
weight filtration to points preserving the same filtration.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
def cocharacterFiltrationAlgebraPointsMap :
    cocharacterFiltrationAlgebraPoints f m B →* cocharacterFiltrationAlgebraPoints f m D := by
  let q := ((yonedaGrp.obj G).map (specOverHom ℝ a).op).hom
  refine { toFun := fun x ↦ ⟨q x.val, ?_⟩
           map_one' := Subtype.ext q.map_one
           map_mul' := fun x y ↦ Subtype.ext (q.map_mul x.val y.val) }
  change (generalLinearPointHom G.X.left n D f (specOverHom ℝ a ≫ x.val) :
    Matrix (Fin n) (Fin n) D).BlockTriangular (fun i ↦ -m i)
  intro i j hij
  have hz : (generalLinearPointHom G.X.left n B f x.val) i j = 0 := x.property hij
  exact (filtrationAlgebra_entry_precomp f B a x.val i j).trans (by rw [hz, map_zero])

set_option backward.isDefEq.respectTransparency false in
/-- The equal-weight block specialization commutes with all homomorphisms
of commutative real algebras.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem cocharacterFiltrationAlgebraRetraction_natural [IsClosedImmersion f.hom.hom.left]
    (rB : cocharacterFiltrationAlgebraPoints f m B →* (specOver ℝ B ⟶ G.X))
    (rD : cocharacterFiltrationAlgebraPoints f m D →* (specOver ℝ D ⟶ G.X))
    (hB : ∀ (g : cocharacterFiltrationAlgebraPoints f m B) (i j : Fin n),
      (generalLinearPointHom G.X.left n B f (rB g)) i j =
        if m i = m j then (generalLinearPointHom G.X.left n B f g.val) i j else 0)
    (hD : ∀ (g : cocharacterFiltrationAlgebraPoints f m D) (i j : Fin n),
      (generalLinearPointHom G.X.left n D f (rD g)) i j =
        if m i = m j then (generalLinearPointHom G.X.left n D f g.val) i j else 0)
    (g : cocharacterFiltrationAlgebraPoints f m B) :
    specOverHom ℝ a ≫ rB g = rD (cocharacterFiltrationAlgebraPointsMap f m B a g) := by
  apply injective_generalLinearPointHom G.X.left n D f
  apply Units.ext
  apply Matrix.ext
  intro i j
  change (generalLinearPointHom G.X.left n D f (specOverHom ℝ a ≫ rB g)) i j =
    (generalLinearPointHom G.X.left n D f (rD (cocharacterFiltrationAlgebraPointsMap f m B a g))) i j
  rw [filtrationAlgebra_entry_precomp f B a, hB, hD]
  change a (if m i = m j then (generalLinearPointHom G.X.left n B f g.val) i j else 0) =
    if m i = m j then
      (generalLinearPointHom G.X.left n D f (specOverHom ℝ a ≫ g.val)) i j else 0
  rw [filtrationAlgebra_entry_precomp f B a]
  by_cases he : m i = m j <;> simp [he]

end BaseChange

section

variable (c : 𝔾ₘ R ⟶ G)
  (hc : ∀ u : ℝˣ, (generalLinearRealPointHom G.X.left n f (cocharacterRealMap c u) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ)))

set_option backward.isDefEq.respectTransparency false in
include hc in
private theorem cocharacter_matrix_realUnit_baseChange (u : ℝˣ) :
    (generalLinearPointHom G.X.left n B f
      (specOverHom ℝ (Algebra.ofId ℝ B) ≫ cocharacterRealMap c u) :
        Matrix (Fin n) (Fin n) B) =
      Matrix.diagonal (fun i ↦
        (((Units.map (algebraMap ℝ B).toMonoidHom u) ^ m i : Bˣ) : B)) := by
  let b := specOverHom ℝ (Algebra.ofId ℝ B)
  let uB : ℝˣ →* Bˣ := Units.map (algebraMap ℝ B).toMonoidHom
  let y := cocharacterRealMap c u ≫ f.hom.hom
  have hy := congrArg Units.val
    (GeneralLinear.schemePointsMulEquiv_mapValue n ℝ (Algebra.ofId ℝ B) y)
  change (GeneralLinear.schemePointsMulEquiv n B (b ≫ y) : Matrix (Fin n) (Fin n) B) =
    (algebraMap ℝ B).mapMatrix
      (generalLinearRealPointHom G.X.left n f (cocharacterRealMap c u) :
        Matrix (Fin n) (Fin n) ℝ) at hy
  rw [hc u, RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)] at hy
  change (GeneralLinear.schemePointsMulEquiv n B
    ((b ≫ cocharacterRealMap c u) ≫ f.hom.hom) : Matrix (Fin n) (Fin n) B) = _
  rw [Category.assoc]
  change (GeneralLinear.schemePointsMulEquiv n B (b ≫ y) : Matrix (Fin n) (Fin n) B) = _
  refine hy.trans (congrArg Matrix.diagonal ?_)
  funext i
  exact congrArg Units.val (map_zpow uB u (m i))

variable [IsClosedImmersion f.hom.hom.left]

set_option backward.isDefEq.respectTransparency false in
include hc in
private theorem exists_cocharacterFiltrationAlgebraPolynomialCurve
    (g : cocharacterFiltrationAlgebraPoints f m B) :
    ∃ curve : specOver ℝ (Polynomial B) ⟶ G.X,
      (∀ t : B, generalLinearPointHom G.X.left n B f
        (specOverHom ℝ (polynomialEvaluation t) ≫ curve) =
        Matrix.GeneralLinearGroup.map (Polynomial.evalRingHom t)
          (cocharacterFiltrationAlgebraPolynomial f m B g)) ∧
      (∀ u : ℝˣ, specOverHom ℝ (polynomialEvaluation (algebraMap ℝ B (u : ℝ))) ≫ curve =
        let x := specOverHom ℝ (Algebra.ofId ℝ B) ≫ cocharacterRealMap c u
        x * g.val * x⁻¹) ∧
      generalLinearPointHom G.X.left n (Polynomial B) f curve =
        cocharacterFiltrationAlgebraPolynomial f m B g := by
  let U := cocharacterFiltrationAlgebraPolynomial f m B g
  let v : specOver ℝ (Polynomial B) ⟶ (GeneralLinear.groupScheme ℝ n).X :=
    (GeneralLinear.schemePointsMulEquiv n (Polynomial B)).symm U
  let ρ := generalLinearPointHom G.X.left n B f
  let b := specOverHom ℝ (Algebra.ofId ℝ B)
  let cB : ℝˣ →* (specOver ℝ B ⟶ G.X) :=
    (((yonedaGrp.obj G).map b.op).hom).comp (cocharacterRealMap c)
  let uB : ℝˣ →* Bˣ := Units.map (algebraMap ℝ B).toMonoidHom
  have hv (t : B) :
      GeneralLinear.schemePointsMulEquiv n B (specOverHom ℝ (polynomialEvaluation t) ≫ v) =
        Matrix.GeneralLinearGroup.map (Polynomial.evalRingHom t) U := by
    have hmap : GeneralLinear.schemePointsMulEquiv n B
        (specOverHom ℝ (polynomialEvaluation t) ≫ v) =
          Matrix.GeneralLinearGroup.map (polynomialEvaluation t).toRingHom
            (GeneralLinear.schemePointsMulEquiv n (Polynomial B) v) :=
      GeneralLinear.schemePointsMulEquiv_mapValue n (Polynomial B) (polynomialEvaluation t) v
    have he : (polynomialEvaluation t).toRingHom = Polynomial.evalRingHom t :=
      Polynomial.coe_aeval_eq_evalRingHom t
    have hU : GeneralLinear.schemePointsMulEquiv n (Polynomial B) v = U :=
      MulEquiv.apply_symm_apply _ _
    exact hmap.trans (congrArg₂ (fun a b ↦ Matrix.GeneralLinearGroup.map a b) he hU)
  have hcB (u : ℝˣ) : (ρ (cB u) : Matrix (Fin n) (Fin n) B) =
      Matrix.diagonal (fun i ↦ (((uB u) ^ m i : Bˣ) : B)) :=
    cocharacter_matrix_realUnit_baseChange f m B c hc u
  have hR (u : ℝˣ) : ρ (cB u * g.val * (cB u)⁻¹) =
      Matrix.GeneralLinearGroup.map (Polynomial.evalRingHom (algebraMap ℝ B (u : ℝ))) U := by
    have hi : (ρ ((cB u)⁻¹) : Matrix (Fin n) (Fin n) B) =
        Matrix.diagonal (fun i ↦ (((uB u) ^ (-m i) : Bˣ) : B)) := by
      rw [← map_inv cB, hcB]
      simp only [map_inv, inv_zpow, zpow_neg]
    apply Units.ext
    simp only [map_mul, Units.val_mul, hcB, hi]
    exact (cocharacterConjugationFamily_eval_unit m
      (cocharacterFiltrationAlgebraMatrixHom f m B g) (uB u)).symm
  let : IsAffine (GeneralLinear.groupScheme ℝ n).X.left := inferInstanceAs
    (IsAffine (Spec (.of (GeneralLinear.coordinateHopfAlgebra ℝ n))))
  obtain ⟨curve, hcurve⟩ := exists_factor_of_polynomial_scalarPoints f.hom.hom v
    (Set.Ioi 0) (Set.Ioi_infinite 0) (by
      intro t ht
      let u := Units.mk0 t (ne_of_gt ht)
      refine ⟨cB u * g.val * (cB u)⁻¹, (GeneralLinear.schemePointsMulEquiv n B).injective ?_⟩
      exact (hR u).trans (hv (algebraMap ℝ B t)).symm)
  have hM (t : B) :
      ρ (specOverHom ℝ (polynomialEvaluation t) ≫ curve) =
        Matrix.GeneralLinearGroup.map (Polynomial.evalRingHom t) U := by
    change GeneralLinear.schemePointsMulEquiv n B
      ((specOverHom ℝ (polynomialEvaluation t) ≫ curve) ≫ f.hom.hom) = _
    rw [Category.assoc, hcurve]
    exact hv t
  refine ⟨curve, hM, ?_, ?_⟩
  · intro u
    apply injective_generalLinearPointHom G.X.left n B f
    exact (hM _).trans (hR u).symm
  · change GeneralLinear.schemePointsMulEquiv n (Polynomial B) (curve ≫ f.hom.hom) = U
    rw [hcurve]
    exact MulEquiv.apply_symm_apply _ _

set_option backward.isDefEq.respectTransparency false in
include hc in
/-- The conjugation extension has the prescribed polynomial matrix over the
entire affine line, and its values at the real units and at zero are explicit.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_cocharacterFiltrationAlgebraConjugationCurve_with_matrix
    (g : cocharacterFiltrationAlgebraPoints f m B) :
    ∃ curve : specOver ℝ (Polynomial B) ⟶ G.X,
      (∀ i j, (generalLinearPointHom G.X.left n (Polynomial B) f curve) i j =
        Polynomial.C ((generalLinearPointHom G.X.left n B f g.val) i j) *
          Polynomial.X ^ (m i - m j).toNat) ∧
      (∀ u : ℝˣ, specOverHom ℝ ((Polynomial.aeval (algebraMap ℝ B (u : ℝ)) :
          Polynomial B →ₐ[B] B).restrictScalars ℝ) ≫ curve =
        let x := specOverHom ℝ (Algebra.ofId ℝ B) ≫ cocharacterRealMap c u
        x * g.val * x⁻¹) ∧
      ∀ i j, (generalLinearPointHom G.X.left n B f
          (specOverHom ℝ ((Polynomial.aeval (0 : B) : Polynomial B →ₐ[B] B).restrictScalars ℝ) ≫
            curve)) i j =
        if m i = m j then (generalLinearPointHom G.X.left n B f g.val) i j else 0 := by
  obtain ⟨curve, hM, hcurve, hpoly⟩ :=
    exists_cocharacterFiltrationAlgebraPolynomialCurve f m B c hc g
  refine ⟨curve, fun i j ↦ ?_, hcurve, fun i j ↦ ?_⟩
  · rw [hpoly]
    rfl
  · change (generalLinearPointHom G.X.left n B f (specOverHom ℝ (polynomialEvaluation 0) ≫ curve))
      i j = _
    rw [hM]
    exact cocharacterConjugationFamily_eval_zero m (cocharacterFiltrationAlgebraMatrixHom f m B g) i j

set_option backward.isDefEq.respectTransparency false in
include hc in
/-- The cocharacter conjugation curve exists over every commutative real
algebra. At zero its matrix consists of the equal-weight blocks.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_cocharacterFiltrationAlgebraConjugationCurve
    (g : cocharacterFiltrationAlgebraPoints f m B) :
    ∃ curve : specOver ℝ (Polynomial B) ⟶ G.X,
      (∀ u : ℝˣ, specOverHom ℝ ((Polynomial.aeval (algebraMap ℝ B (u : ℝ)) :
          Polynomial B →ₐ[B] B).restrictScalars ℝ) ≫ curve =
        let x := specOverHom ℝ (Algebra.ofId ℝ B) ≫ cocharacterRealMap c u
        x * g.val * x⁻¹) ∧
      ∀ i j, (generalLinearPointHom G.X.left n B f
          (specOverHom ℝ ((Polynomial.aeval (0 : B) : Polynomial B →ₐ[B] B).restrictScalars ℝ) ≫
            curve)) i j =
        if m i = m j then (generalLinearPointHom G.X.left n B f g.val) i j else 0 := by
  obtain ⟨curve, _, hcurve, hzero⟩ :=
    exists_cocharacterFiltrationAlgebraConjugationCurve_with_matrix f m B c hc g
  exact ⟨curve, hcurve, hzero⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
include hc in
/-- The weight-filtration stabilizer consists exactly of those points whose
cocharacter conjugation morphism on the punctured affine line extends to
the affine line, over every commutative real algebra.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem mem_cocharacterFiltrationAlgebraPoints_iff_exists_extension
    (x : specOver ℝ B ⟶ G.X) :
    x ∈ cocharacterFiltrationAlgebraPoints f m B ↔
      ∃ curve : specOver ℝ (Polynomial B) ⟶ G.X,
        specOverHom ℝ ((Polynomial.toLaurentAlg :
          Polynomial B →ₐ[B] LaurentPolynomial B).restrictScalars ℝ) ≫ curve =
        let t := specOverHom ℝ (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId ℝ B)) ≫ c.hom.hom
        t * (specOverHom ℝ (IsScalarTower.toAlgHom ℝ B (LaurentPolynomial B)) ≫ x) * t⁻¹ := by
  let j := specOverHom ℝ ((Polynomial.toLaurentAlg :
    Polynomial B →ₐ[B] LaurentPolynomial B).restrictScalars ℝ)
  let a := specOverHom ℝ (IsScalarTower.toAlgHom ℝ B (LaurentPolynomial B))
  let t := laurentParameter B ≫ c.hom.hom
  let orbit := t * (a ≫ x) * t⁻¹
  let b := specOverHom ℝ (Algebra.ofId ℝ B)
  let ρ := generalLinearPointHom G.X.left n B f
  let uB : ℝˣ →* Bˣ := Units.map (algebraMap ℝ B).toMonoidHom
  change x ∈ cocharacterFiltrationAlgebraPoints f m B ↔ ∃ curve, j ≫ curve = orbit
  have hj (u : ℝˣ) : specOverHom ℝ (laurentScalarEvaluation B u) ≫ j =
      specOverHom ℝ (polynomialEvaluation (algebraMap ℝ B (u : ℝ))) := by
    have h : (laurentScalarEvaluation B u).comp
        ((Polynomial.toLaurentAlg : Polynomial B →ₐ[B] LaurentPolynomial B).restrictScalars ℝ) =
        polynomialEvaluation (algebraMap ℝ B (u : ℝ)) := by
      apply AlgHom.ext
      intro p
      change laurentScalarEvaluation B u (Polynomial.toLaurent p) =
        p.eval (algebraMap ℝ B (u : ℝ))
      exact laurentScalarEvaluation_toLaurent u p
    dsimp only [j]
    rw [specOverHom_comp_of_comp, h]
  have horbit (u : ℝˣ) : specOverHom ℝ (laurentScalarEvaluation B u) ≫ orbit =
      (b ≫ cocharacterRealMap c u) * x * (b ≫ cocharacterRealMap c u)⁻¹ := by
    let ev := specOverHom ℝ (laurentScalarEvaluation B u)
    have ht : ev ≫ t = b ≫ cocharacterRealMap c u := by
      dsimp only [t, b, ev]
      rw [← Category.assoc, laurentParameter_at_realUnit, Category.assoc, cocharacterRealMap_apply]
    have ha : ev ≫ a = 𝟙 _ := by
      dsimp only [ev, a]
      rw [specOverHom_comp_of_comp]
      have h : (laurentScalarEvaluation B u).comp
          (IsScalarTower.toAlgHom ℝ B (LaurentPolynomial B)) = AlgHom.id ℝ B := by
        ext z
        change LaurentPolynomial.eval₂ (RingHom.id B) (uB u) (LaurentPolynomial.C z) = z
        rw [LaurentPolynomial.eval₂_C, RingHom.id_apply]
      rw [h]
      apply Over.OverMorphism.ext
      change Spec.map (𝟙 (CommRingCat.of B)) = 𝟙 _
      exact Spec.map_id _
    let evG := ((yonedaGrp.obj G).map ev.op).hom
    change evG (t * (a ≫ x) * t⁻¹) = _
    have hx : evG (a ≫ x) = x := by
      change ev ≫ a ≫ x = x
      rw [← Category.assoc, ha, Category.id_comp]
    simp only [map_mul, map_inv, hx, show evG t = b ≫ cocharacterRealMap c u from ht]
  have hmatrix (i k : Fin n) :
      (generalLinearPointHom G.X.left n (LaurentPolynomial B) f orbit) i k =
        LaurentPolynomial.C ((ρ x) i k) * LaurentPolynomial.T (m i - m k) := by
    apply laurent_eq_of_scalarEvaluations
    intro u _
    rw [← filtrationAlgebra_entry_precomp, horbit]
    change (ρ _) i k = LaurentPolynomial.eval₂ (RingHom.id B) (uB u) _
    rw [LaurentPolynomial.eval₂_C_mul_T, RingHom.id_apply]
    let cB : ℝˣ →* (specOver ℝ B ⟶ G.X) :=
      (((yonedaGrp.obj G).map b.op).hom).comp (cocharacterRealMap c)
    have hcB (v : ℝˣ) : (ρ (cB v) : Matrix (Fin n) (Fin n) B) =
        Matrix.diagonal (fun i ↦ (((uB v) ^ m i : Bˣ) : B)) :=
      cocharacter_matrix_realUnit_baseChange f m B c hc v
    have hi : (ρ ((cB u)⁻¹) : Matrix (Fin n) (Fin n) B) =
        Matrix.diagonal (fun i ↦ (((uB u) ^ (-m i) : Bˣ) : B)) := by
      rw [← map_inv cB, hcB]
      simp only [map_inv, inv_zpow, zpow_neg]
    change (ρ (cB u * x * (cB u)⁻¹) : Matrix (Fin n) (Fin n) B) i k = _
    have he : (ρ (cB u * x * (cB u)⁻¹) : Matrix (Fin n) (Fin n) B) =
        Matrix.diagonal (fun i ↦ (((uB u) ^ m i : Bˣ) : B)) * (ρ x : Matrix (Fin n) (Fin n) B) *
          Matrix.diagonal (fun i ↦ (((uB u) ^ (-m i) : Bˣ) : B)) := by
      simp only [map_mul, Units.val_mul, hcB, hi]
    rw [he, Matrix.mul_diagonal, Matrix.diagonal_mul, sub_eq_add_neg, zpow_add, Units.val_mul,
      mul_comm _ ((ρ x) i k), mul_assoc]
  constructor
  · intro hx
    let g : cocharacterFiltrationAlgebraPoints f m B := ⟨x, hx⟩
    obtain ⟨curve, _, hcurve, _⟩ := exists_cocharacterFiltrationAlgebraPolynomialCurve f m B c hc g
    refine ⟨curve, injective_generalLinearPointHom G.X.left n (LaurentPolynomial B) f ?_⟩
    apply Units.ext
    apply Matrix.ext
    intro i k
    apply laurent_eq_of_scalarEvaluations
    intro u _
    rw [← filtrationAlgebra_entry_precomp, ← filtrationAlgebra_entry_precomp,
      ← Category.assoc, hj, hcurve, horbit]
  · rintro ⟨curve, hcurve⟩
    change (ρ x : Matrix (Fin n) (Fin n) B).BlockTriangular (fun i ↦ -m i)
    intro i k hik
    let p := (generalLinearPointHom G.X.left n (Polynomial B) f curve) i k
    have he := filtrationAlgebra_entry_precomp f (Polynomial B)
      ((Polynomial.toLaurentAlg : Polynomial B →ₐ[B] LaurentPolynomial B).restrictScalars ℝ) curve i k
    change (generalLinearPointHom G.X.left n (LaurentPolynomial B) f (j ≫ curve)) i k =
      Polynomial.toLaurent p at he
    rw [hcurve, hmatrix, ← LaurentPolynomial.single_eq_C_mul_T] at he
    have hh := congrArg (fun p : LaurentPolynomial B ↦ p.coeff (m i - m k)) he
    have hneg : m i - m k ∉ Set.range (Nat.castEmbedding : ℕ ↪ ℤ) := by
      rintro ⟨d, hd⟩
      change (d : ℤ) = m i - m k at hd
      dsimp at hik
      omega
    have hz : (Polynomial.toLaurent p).coeff (m i - m k) = 0 := by
      rw [LaurentPolynomial.coeff_toLaurent]
      exact Finsupp.mapDomain_of_notMem_range p.toFinsupp.coeff _ hneg
    simpa only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, hz] using hh

set_option backward.isDefEq.respectTransparency false in
include hc in
/-- Evaluation at zero projects the original weight-filtration stabilizer
over every commutative real algebra onto its block-diagonal subgroup.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_cocharacterFiltrationAlgebraRetraction :
    ∃ r : cocharacterFiltrationAlgebraPoints f m B →* (specOver ℝ B ⟶ G.X),
      (∀ (g : cocharacterFiltrationAlgebraPoints f m B) (i j : Fin n),
        (generalLinearPointHom G.X.left n B f (r g)) i j =
          if m i = m j then (generalLinearPointHom G.X.left n B f g.val) i j else 0) ∧
      ∀ x : specOver ℝ B ⟶ G.X, x ∈ r.range ↔
        ∀ i j : Fin n, m i ≠ m j → (generalLinearPointHom G.X.left n B f x) i j = 0 := by
  choose curve hcurve using exists_cocharacterFiltrationAlgebraPolynomialCurve f m B c hc
  let r (g : cocharacterFiltrationAlgebraPoints f m B) :=
    specOverHom ℝ (polynomialEvaluation (0 : B)) ≫ curve g
  let ρ := generalLinearPointHom G.X.left n B f
  let F := (Matrix.GeneralLinearGroup.map (Polynomial.evalRingHom (0 : B))).comp
    (cocharacterFiltrationAlgebraPolynomial f m B)
  have hr (g : cocharacterFiltrationAlgebraPoints f m B) : ρ (r g) = F g := (hcurve g).1 0
  have hρ := injective_generalLinearPointHom G.X.left n B f
  let rHom : cocharacterFiltrationAlgebraPoints f m B →* (specOver ℝ B ⟶ G.X) :=
    { toFun := r
      map_one' := hρ (by rw [hr, map_one, map_one])
      map_mul' := fun g h ↦ hρ (by
        change ρ (r (g * h)) = ρ (r g * r h)
        rw [map_mul, hr, hr, hr, map_mul]) }
  have hentries (g : cocharacterFiltrationAlgebraPoints f m B) (i j : Fin n) :
      (ρ (rHom g)) i j = if m i = m j then (ρ g.val) i j else 0 := by
    change (ρ (r g)) i j = _
    rw [hr]
    exact cocharacterConjugationFamily_eval_zero m (cocharacterFiltrationAlgebraMatrixHom f m B g) i j
  refine ⟨rHom, hentries, fun x ↦ ?_⟩
  constructor
  · rintro ⟨g, rfl⟩ i j hij
    rw [hentries, if_neg hij]
  · intro hx
    have hxP : x ∈ cocharacterFiltrationAlgebraPoints f m B := by
      change (ρ x : Matrix (Fin n) (Fin n) B).BlockTriangular (fun i ↦ -m i)
      intro i j hij
      exact hx i j (fun he ↦ by simp [he] at hij)
    let g : cocharacterFiltrationAlgebraPoints f m B := ⟨x, hxP⟩
    refine ⟨g, hρ (Units.ext ?_)⟩
    apply Matrix.ext
    intro i j
    change (ρ (rHom g)) i j = (ρ x) i j
    rw [hentries]
    split
    · rfl
    · exact (hx i j ‹_›).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
include hc in
/-- Polynomial conjugation at each scalar is a group endomorphism of the
weight-filtration stabilizer. Composition multiplies the scalar parameters.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_cocharacterFiltrationAlgebraAction :
    ∃ σ : B →* Monoid.End (cocharacterFiltrationAlgebraPoints f m B),
      (∀ (t : B) (x : cocharacterFiltrationAlgebraPoints f m B) (i k : Fin n),
        (generalLinearPointHom G.X.left n B f (σ t x).val) i k =
          (generalLinearPointHom G.X.left n B f x.val) i k * t ^ (m i - m k).toNat) ∧
      ∀ (a : ℝˣ) (x : cocharacterFiltrationAlgebraPoints f m B),
        (σ (algebraMap ℝ B (a : ℝ)) x).val =
          let q := specOverHom ℝ (Algebra.ofId ℝ B) ≫ cocharacterRealMap c a
          q * x.val * q⁻¹ := by
  choose curve hcurve using exists_cocharacterFiltrationAlgebraPolynomialCurve f m B c hc
  let P := cocharacterFiltrationAlgebraPoints f m B
  let ρ := generalLinearPointHom G.X.left n B f
  let v (t : B) (x : P) := specOverHom ℝ (polynomialEvaluation t) ≫ curve x
  let F (t : B) := (Matrix.GeneralLinearGroup.map (Polynomial.evalRingHom t)).comp
    (cocharacterFiltrationAlgebraPolynomial f m B)
  have hv (t : B) (x : P) : ρ (v t x) = F t x := (hcurve x).1 t
  have hentry (t : B) (x : P) (i k : Fin n) :
      (ρ (v t x)) i k = (ρ x.val) i k * t ^ (m i - m k).toNat := by
    rw [hv]
    change Polynomial.eval t (Polynomial.C ((ρ x.val) i k) *
      Polynomial.X ^ (m i - m k).toNat) = _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hmem (t : B) (x : P) : v t x ∈ P := by
    change (ρ (v t x) : Matrix (Fin n) (Fin n) B).BlockTriangular (fun i ↦ -m i)
    intro i k hik
    have hx : (ρ x.val) i k = 0 := x.property hik
    rw [hentry, hx, zero_mul]
  have hρ := injective_generalLinearPointHom G.X.left n B f
  let σ (t : B) : Monoid.End P :=
    { toFun := fun x ↦ ⟨v t x, hmem t x⟩
      map_one' := Subtype.ext (hρ (by
        change ρ (v t 1) = ρ (1 : specOver ℝ B ⟶ G.X)
        rw [hv, map_one, map_one]))
      map_mul' := fun x y ↦ Subtype.ext (hρ (by
        change ρ (v t (x * y)) = ρ (v t x * v t y)
        rw [map_mul, hv, hv, hv, map_mul])) }
  have hext (x y : P) (h : ∀ i k, (ρ x.val) i k = (ρ y.val) i k) : x = y := by
    apply Subtype.ext
    apply hρ
    apply Units.ext
    exact Matrix.ext h
  let action : B →* Monoid.End P :=
    { toFun := σ
      map_one' := by
        ext x : 1
        apply hext
        intro i k
        change (ρ (v 1 x)) i k = _
        rw [hentry, one_pow, mul_one]
        rfl
      map_mul' := fun t u ↦ by
        ext x : 1
        apply hext
        intro i k
        change (ρ (v (t * u) x)) i k = (ρ (v t (σ u x))) i k
        rw [hentry, hentry, mul_pow]
        change _ = (ρ (v u x)) i k * _
        rw [hentry]
        ring }
  exact ⟨action, hentry, fun a x ↦ (hcurve x).2.1 a⟩

end

set_option backward.isDefEq.respectTransparency false in
/-- The endomorphisms of the filtration stabilizer given by the polynomial
entry formula commute with base change in both the point and the parameter.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem cocharacterFiltrationAlgebraAction_natural [IsClosedImmersion f.hom.hom.left]
    {D : Type} [CommRing D] [Algebra ℝ D] (a : B →ₐ[ℝ] D)
    (σ : B →* Monoid.End (cocharacterFiltrationAlgebraPoints f m B))
    (τ : D →* Monoid.End (cocharacterFiltrationAlgebraPoints f m D))
    (hσ : ∀ t (x : cocharacterFiltrationAlgebraPoints f m B) (i k : Fin n),
      (generalLinearPointHom G.X.left n B f (σ t x).val) i k =
        (generalLinearPointHom G.X.left n B f x.val) i k * t ^ (m i - m k).toNat)
    (hτ : ∀ t (x : cocharacterFiltrationAlgebraPoints f m D) (i k : Fin n),
      (generalLinearPointHom G.X.left n D f (τ t x).val) i k =
        (generalLinearPointHom G.X.left n D f x.val) i k * t ^ (m i - m k).toNat)
    (t : B) (x : cocharacterFiltrationAlgebraPoints f m B) :
    cocharacterFiltrationAlgebraPointsMap f m B a (σ t x) =
      τ (a t) (cocharacterFiltrationAlgebraPointsMap f m B a x) := by
  apply Subtype.ext
  apply injective_generalLinearPointHom G.X.left n D f
  apply Units.ext
  apply Matrix.ext
  intro i k
  change (generalLinearPointHom G.X.left n D f (specOverHom ℝ a ≫ (σ t x).val)) i k = _
  rw [filtrationAlgebra_entry_precomp, hσ, hτ]
  change _ = (generalLinearPointHom G.X.left n D f (specOverHom ℝ a ≫ x.val)) i k * _
  rw [filtrationAlgebra_entry_precomp, map_mul, map_pow]

end Langlands.RealCoveringGroups
