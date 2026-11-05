import LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearRankOneIntegration
import LanglandsLean.AlgebraicGeometry.RealPointsLinearRepresentation
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.Nilpotent.Exp
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-! # Algebraicity of the root curves -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Matrix
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

/-- A nonzero adjoint eigenvalue in a finite-dimensional associative algebra
forces its eigenvector to be nilpotent. -/
theorem isNilpotent_of_commutator_eq_smul {A : Type*} [Ring A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] {h e : A} {c : ℝ} (hc : c ≠ 0)
    (he : h * e - e * h = c • e) : IsNilpotent e := by
  let d : Module.End ℝ A := LieAlgebra.ad ℝ A h
  have hp (k : ℕ) : h * e ^ k - e ^ k * h = ((k : ℝ) * c) • e ^ k := by
    induction k with
    | zero => simp
    | succ k hk =>
      rw [pow_succ]
      calc
        _ = (h * e ^ k - e ^ k * h) * e + e ^ k * (h * e - e * h) := by
          noncomm_ring
        _ = ((↑(k + 1) : ℝ) * c) • (e ^ k * e) := by
          rw [hk, he, smul_mul_assoc, mul_smul_comm, ← add_smul]
          congr 1
          push_cast
          ring
  by_contra hn
  have hsub : Set.range (fun k : ℕ ↦ (k : ℝ) * c) ⊆ {a | d.HasEigenvalue a} := by
    rintro _ ⟨k, rfl⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := e ^ k) <|
      Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hp k), fun hz ↦ hn ⟨k, hz⟩⟩
  have hinj : Function.Injective (fun k : ℕ ↦ (k : ℝ) * c) := fun j k hjk ↦
    Nat.cast_injective (mul_right_cancel₀ hc hjk)
  exact (Set.infinite_range_of_injective hinj) (d.finite_hasEigenvalue.subset hsub)

private theorem normedExp_eq_nilpotentExp {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [Module ℚ A] [IsScalarTower ℚ ℝ A] [CompleteSpace A]
    {x : A} (hx : IsNilpotent x) : NormedSpace.exp x = IsNilpotent.exp x := by
  obtain ⟨k, hk⟩ := hx
  rw [IsNilpotent.exp_eq_sum hk]
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  have ht : HasSum (fun j : ℕ ↦ ((j.factorial : ℝ)⁻¹) • x ^ j)
      (∑ j ∈ Finset.range k, ((j.factorial : ℝ)⁻¹) • x ^ j) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    rw [pow_eq_zero_of_le (by simpa using hj) hk, smul_zero]
  simpa only [← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_inv, Rat.cast_natCast] using hs.unique ht

local notation "R" => CommRingCat.of ℝ
local notation "L" => specOver ℝ (Polynomial ℝ)
local notation "S" => specOver ℝ ℝ

set_option backward.isDefEq.respectTransparency false in
private theorem eval_polynomial_appTop {Z : Over (Spec R)} (f : L ⟶ Z)
    (t : ℝ) (a : Γ(Z.left, ⊤)) :
    (ΓSpecIso R).hom ((specOverHom ℝ (Polynomial.aeval t) ≫ f).left.appTop a) =
      ((ΓSpecIso (CommRingCat.of (Polynomial ℝ))).hom (f.left.appTop a)).eval t := by
  rw [Over.comp_left, Scheme.Hom.comp_appTop]
  change ((Spec.map (CommRingCat.ofHom (Polynomial.aeval t).toRingHom)).appTop ≫
    (ΓSpecIso R).hom) (f.left.appTop a) = _
  rw [Scheme.ΓSpecIso_naturality]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A polynomial curve factors through a closed immersion if its real values
factor through it at infinitely many real parameters.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem exists_factor_of_comp_polynomial_infinite_realPoints {Y Z : Over (Spec R)}
    [IsAffine Z.left] (i : Y ⟶ Z) [IsClosedImmersion i.left]
    (f : L ⟶ Z) (s : Set ℝ) (hs : s.Infinite)
    (hf : ∀ t ∈ s, ∃ q : S ⟶ Y, q ≫ i = specOverHom ℝ (Polynomial.aeval t) ≫ f) :
    ∃ g : L ⟶ Y, g ≫ i = f := by
  obtain ⟨hY, hi⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine i.left
  let := hY
  have hk : RingHom.ker i.left.appTop.hom ≤ RingHom.ker f.left.appTop.hom := by
    intro a ha
    change i.left.appTop a = 0 at ha
    change f.left.appTop a = 0
    let e := ΓSpecIso (CommRingCat.of (Polynomial ℝ))
    apply e.commRingCatIsoToRingEquiv.injective
    change e.hom (f.left.appTop a) = e.hom 0
    rw [map_zero e.hom.hom]
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply hs.mono
    intro t ht
    obtain ⟨q, hq⟩ := hf t ht
    have he := congrArg (fun m : S ⟶ Z ↦ (ΓSpecIso R).hom (m.left.appTop a)) hq
    rw [eval_polynomial_appTop, Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      ha, map_zero, map_zero] at he
    exact he.symm
  obtain ⟨g, hg⟩ := affine_factor_of_ker_le i.left hi f.left hk
  refine ⟨Over.homMk g ?_, Over.OverMorphism.ext hg⟩
  rw [← Over.w i, ← Category.assoc, hg, Over.w f]

variable (G : Scheme) [G.Over (Spec R)] [GrpObj (G.asOver (Spec R))] [IsAffine G]

local instance rootCurvePointsTopology : TopologicalSpace (points ℝ G ℝ) :=
  realPointsTopology G
local instance rootCurvePointsT2Space : T2Space (points ℝ G ℝ) := realPoints_t2Space G
local notation "H" => Grp.mk (G.asOver (Spec R))

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace F] {I : ModelWithCorners ℝ E F} [I.Boundaryless]
  [ChartedSpace F (points ℝ G ℝ)] [LieGroup I ∞ (points ℝ G ℝ)]

local instance rootCurveLieGroupMinSmoothness : LieGroup I (minSmoothness ℝ 3) (points ℝ G ℝ) :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
/-- A tangent vector with nonzero adjoint weight gives an algebraic curve
whose real points are its one-parameter subgroup. Its value over any commutative real
algebra is the finite exponential in the chosen faithful representation.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem exists_algebraic_curve_of_lie_eq_smul_over_algebras
    (n : ℕ) (j : H ⟶ TauCeti.GeneralLinear.groupScheme ℝ n)
    [IsClosedImmersion j.hom.hom.left]
    (h e : GroupLieAlgebra I (points ℝ G ℝ)) (c : ℝ) (hc : c ≠ 0) (he : ⁅h, e⁆ = c • e) :
    let r := generalLinearRealPointHom G n j
    let D := LieGroups.unitsLieAlgebraEquiv
      (LieGroups.homLieDifferential (I := I) (J := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) r e)
    ∃ u : L ⟶ (H).X,
      (∀ t : ℝ, specOverHom ℝ (Polynomial.aeval t) ≫ u = lieGroupExp (I := I) (t • e)) ∧
      ∀ (B : Type) [CommRing B] [Algebra ℝ B] [Algebra ℚ B] (t : B),
        (generalLinearPointHom G n B j (specOverHom ℝ (Polynomial.aeval t) ≫ u) :
          Matrix (Fin n) (Fin n) B) = IsNilpotent.exp (t • D.map (algebraMap ℝ B)) := by
  let M := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let r : points ℝ G ℝ →* Mˣ := generalLinearRealPointHom G n j
  have hr : ContMDiff I 𝓘(ℝ, M) ∞ r :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom r (continuous_generalLinearRealPointHom G n j)
  let ρ := (LieGroups.unitsLieAlgebraEquiv (A := M)).toLieHom.comp (LieGroups.homLieHom r hr)
  let D := ρ e
  have hD : IsNilpotent D := isNilpotent_of_commutator_eq_smul hc (h := ρ h) (by
    change ⁅ρ h, ρ e⁆ = c • ρ e
    rw [← ρ.map_lie, he, map_smul])
  let X : Matrix (Fin n) (Fin n) (Polynomial ℝ) :=
    (Polynomial.X : Polynomial ℝ) • D.map (Polynomial.C : ℝ →+* Polynomial ℝ)
  have hD' : IsNilpotent (D.map (Polynomial.C : ℝ →+* Polynomial ℝ)) :=
    hD.map (Polynomial.C.mapMatrix : M →+* Matrix (Fin n) (Fin n) (Polynomial ℝ))
  have hX : IsNilpotent X := hD'.smul Polynomial.X
  let U : Matrix.GeneralLinearGroup (Fin n) (Polynomial ℝ) := (IsNilpotent.isUnit_exp hX).unit
  let target := TauCeti.GeneralLinear.groupScheme ℝ n
  let f : L ⟶ target.X := (TauCeti.GeneralLinear.schemePointsMulEquiv n (Polynomial ℝ)).symm U
  have hEval {B : Type} [CommRing B] [Algebra ℝ B] [Algebra ℚ B] (t : B) :
      (TauCeti.GeneralLinear.schemePointsMulEquiv n B
        (specOverHom ℝ (Polynomial.aeval t) ≫ f) : Matrix (Fin n) (Fin n) B) =
        IsNilpotent.exp (t • D.map (algebraMap ℝ B)) := by
    have hmap : TauCeti.GeneralLinear.schemePointsMulEquiv n B
        (specOverHom ℝ (Polynomial.aeval t) ≫ f) =
        Matrix.GeneralLinearGroup.map (Polynomial.aeval t).toRingHom
          (TauCeti.GeneralLinear.schemePointsMulEquiv n (Polynomial ℝ) f) :=
      TauCeti.GeneralLinear.schemePointsMulEquiv_mapValue n (Polynomial ℝ) (Polynomial.aeval t) f
    have hf : TauCeti.GeneralLinear.schemePointsMulEquiv n (Polynomial ℝ) f = U :=
      MulEquiv.apply_symm_apply _ _
    rw [hmap, hf]
    change (Polynomial.aeval t : Polynomial ℝ →ₐ[ℝ] B).toRingHom.mapMatrix
      (U : Matrix (Fin n) (Fin n) (Polynomial ℝ)) = _
    have hU : (U : Matrix (Fin n) (Fin n) (Polynomial ℝ)) = IsNilpotent.exp X :=
      (IsNilpotent.isUnit_exp hX).unit_spec
    rw [hU, IsNilpotent.map_exp hX]
    congr 1
    ext a b
    simp [X, Matrix.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  have hreal (t : ℝ) : lieGroupExp (I := I) (t • e) ≫ j.hom.hom =
      specOverHom ℝ (Polynomial.aeval t) ≫ f := by
    apply (TauCeti.GeneralLinear.schemePointsMulEquiv n ℝ).injective
    apply Units.ext
    change (r (lieGroupExp (I := I) (t • e)) : M) = _
    rw [hEval, lieGroupExp_naturality r hr, units_val_lieGroupExp, map_smul, map_smul]
    change NormedSpace.exp (t • D) = IsNilpotent.exp (t • D.map (algebraMap ℝ ℝ))
    rw [Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id]
    exact normedExp_eq_nilpotentExp (hD.smul t)
  have : IsAffine target.X.left := inferInstanceAs (IsAffine (Spec (.of
    (TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n))))
  obtain ⟨u, hu⟩ := exists_factor_of_comp_polynomial_infinite_realPoints j.hom.hom f
    Set.univ Set.infinite_univ (fun t _ ↦ ⟨lieGroupExp (I := I) (t • e), hreal t⟩)
  refine ⟨u, fun t ↦ ?_, fun B _ _ _ t ↦ ?_⟩
  · let : Mono j.hom.hom := Over.mono_of_mono_left j.hom.hom
    apply (cancel_mono j.hom.hom).mp
    rw [Category.assoc, hu, hreal]
  · change (TauCeti.GeneralLinear.schemePointsMulEquiv n B
      ((specOverHom ℝ (Polynomial.aeval t) ≫ u) ≫ j.hom.hom) :
        Matrix (Fin n) (Fin n) B) = _
    rw [Category.assoc, hu]
    exact hEval t

set_option backward.isDefEq.respectTransparency false in
/-- A tangent vector with nonzero adjoint weight gives an algebraic curve
whose real points are its one-parameter subgroup. On complex points the
curve is the finite exponential in the chosen faithful representation.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem exists_algebraic_curve_of_lie_eq_smul
    (n : ℕ) (j : H ⟶ TauCeti.GeneralLinear.groupScheme ℝ n)
    [IsClosedImmersion j.hom.hom.left]
    (h e : GroupLieAlgebra I (points ℝ G ℝ)) (c : ℝ) (hc : c ≠ 0) (he : ⁅h, e⁆ = c • e) :
    let r := generalLinearRealPointHom G n j
    let D := LieGroups.unitsLieAlgebraEquiv
      (LieGroups.homLieDifferential (I := I) (J := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) r e)
    ∃ u : L ⟶ (H).X,
      (∀ t : ℝ, specOverHom ℝ (Polynomial.aeval t) ≫ u = lieGroupExp (I := I) (t • e)) ∧
      ∀ t : ℂ, (generalLinearPointHom G n ℂ j (specOverHom ℝ (Polynomial.aeval t) ≫ u) :
        Matrix (Fin n) (Fin n) ℂ) = IsNilpotent.exp (t • D.map (algebraMap ℝ ℂ)) := by
  obtain ⟨u, hu, hf⟩ := exists_algebraic_curve_of_lie_eq_smul_over_algebras G n j h e c hc he
  exact ⟨u, hu, hf ℂ⟩

set_option backward.isDefEq.respectTransparency false in
/-- Two morphisms from the real affine line to an affine scheme agree if
they agree at every real parameter. -/
theorem affineLineHom_ext_of_realPoints {Z : Over (Spec R)} [IsAffine Z.left]
    {f g : L ⟶ Z}
    (h : ∀ t : ℝ, specOverHom ℝ (Polynomial.aeval t) ≫ f =
      specOverHom ℝ (Polynomial.aeval t) ≫ g) : f = g := by
  have he : f.left.appTop = g.left.appTop := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    apply (ΓSpecIso (CommRingCat.of (Polynomial ℝ))).commRingCatIsoToRingEquiv.injective
    apply Polynomial.funext
    intro t
    have h' := congrArg (fun q : S ⟶ Z ↦ (ΓSpecIso R).hom (q.left.appTop a)) (h t)
    exact (eval_polynomial_appTop f t a).symm.trans
      (h'.trans (eval_polynomial_appTop g t a))
  apply Over.OverMorphism.ext
  apply (cancel_mono Z.left.toSpecΓ).mp
  rw [Scheme.toSpecΓ_naturality, Scheme.toSpecΓ_naturality, he]

set_option backward.isDefEq.respectTransparency false in
/-- A prescribed algebraic root curve has the finite exponential formula in a
faithful representation over every commutative real algebra, including the
algebra of dual numbers.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem algebraic_curve_eq_finite_exp_of_lie_eq_smul
    (n : ℕ) (j : H ⟶ TauCeti.GeneralLinear.groupScheme ℝ n)
    [IsClosedImmersion j.hom.hom.left]
    (h e : GroupLieAlgebra I (points ℝ G ℝ)) (c : ℝ) (hc : c ≠ 0) (he : ⁅h, e⁆ = c • e)
    (u : L ⟶ (H).X)
    (hu : ∀ t : ℝ, specOverHom ℝ (Polynomial.aeval t) ≫ u = lieGroupExp (I := I) (t • e))
    (B : Type) [CommRing B] [Algebra ℝ B] [Algebra ℚ B] (t : B) :
    let r := generalLinearRealPointHom G n j
    let D := LieGroups.unitsLieAlgebraEquiv
      (LieGroups.homLieDifferential (I := I) (J := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) r e)
    (generalLinearPointHom G n B j (specOverHom ℝ (Polynomial.aeval t) ≫ u) :
      Matrix (Fin n) (Fin n) B) = IsNilpotent.exp (t • D.map (algebraMap ℝ B)) := by
  obtain ⟨v, hv, hf⟩ := exists_algebraic_curve_of_lie_eq_smul_over_algebras G n j h e c hc he
  let : IsAffine (H).X.left := inferInstanceAs (IsAffine G)
  have huv : u = v := affineLineHom_ext_of_realPoints (fun x ↦ (hu x).trans (hv x).symm)
  rw [huv]
  exact hf B t

set_option backward.isDefEq.respectTransparency false in
/-- Negation of the parameter in an algebraic root curve gives the inverse
point over every real algebra.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem algebraic_curve_eval_neg_eq_inv
    (e : GroupLieAlgebra I (points ℝ G ℝ)) (u : L ⟶ (H).X)
    (hu : ∀ t : ℝ, specOverHom ℝ (Polynomial.aeval t) ≫ u = lieGroupExp (I := I) (t • e))
    {B : Type} [CommRing B] [Algebra ℝ B] (t : B) :
    specOverHom ℝ (Polynomial.aeval (-t)) ≫ u =
      (specOverHom ℝ (Polynomial.aeval t) ≫ u)⁻¹ := by
  let r := specOverHom ℝ (Polynomial.aeval (-(Polynomial.X : Polynomial ℝ)))
  have hr {A : Type} [CommRing A] [Algebra ℝ A] (s : A) :
      specOverHom ℝ (Polynomial.aeval s) ≫ r = specOverHom ℝ (Polynomial.aeval (-s)) := by
    let a : Polynomial ℝ →ₐ[ℝ] A := Polynomial.aeval s
    let b : Polynomial ℝ →ₐ[ℝ] Polynomial ℝ := Polynomial.aeval (-(Polynomial.X : Polynomial ℝ))
    let c : Polynomial ℝ →ₐ[ℝ] A := Polynomial.aeval (-s)
    have h : a.comp b = c := by
      apply Polynomial.algHom_ext
      simp only [a, b, c, AlgHom.comp_apply, Polynomial.aeval_X, map_neg]
    apply Over.OverMorphism.ext
    change CategoryStruct.comp (Spec.map (CommRingCat.ofHom a.toRingHom))
      (Spec.map (CommRingCat.ofHom b.toRingHom)) = Spec.map (CommRingCat.ofHom c.toRingHom)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f : Polynomial ℝ →ₐ[ℝ] A ↦ Spec.map (CommRingCat.ofHom f.toRingHom)) h
  let : IsAffine (H).X.left := inferInstanceAs (IsAffine G)
  have he : r ≫ u = u⁻¹ := by
    apply affineLineHom_ext_of_realPoints
    intro s
    rw [← Category.assoc, hr, GrpObj.comp_inv, hu (-s), hu s, neg_smul, lieGroupExp_neg]
  rw [← GrpObj.comp_inv, ← he, ← Category.assoc, hr]

end Langlands.RealCoveringGroups
