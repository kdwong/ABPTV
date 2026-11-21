import LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.UnipotentPolynomialPowers
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Polynomial powers and tangent curves in closed matrix groups

The home entry is `unitary_shimura.cocharacter_conjugation`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped BigOperators CategoryTheory.MonObj

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R

theorem polynomial_eq_zero_of_eval_real_scalars
    {B : Type} [CommRing B] [Algebra ℝ B]
    (p : Polynomial B) (s : Set ℝ) (hs : s.Infinite)
    (hp : ∀ t ∈ s, p.eval (algebraMap ℝ B t) = 0) : p = 0 := by
  classical
  ext j
  simp only [Polynomial.coeff_zero]
  by_contra hne
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero ℝ hne
  let q : Polynomial ℝ := ∑ i ∈ p.support, Polynomial.monomial i (l (p.coeff i))
  have hq : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply hs.mono
    intro t ht
    change q.eval t = 0
    have he : q.eval t = l (p.eval (algebraMap ℝ B t)) := by
      simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
      rw [Polynomial.eval_eq_sum, Polynomial.sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← map_pow, mul_comm (p.coeff i), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    rw [he, hp t ht, map_zero]
  have hmem : j ∈ p.support := Polynomial.mem_support_iff.mpr hne
  apply hl
  have hcoeff := congrArg (fun q : Polynomial ℝ ↦ q.coeff j) hq
  simpa [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hmem] using hcoeff

/-- Evaluation of a polynomial at a scalar. This auxiliary definition is deliberately unmarked. -/
def polynomialEvaluation {B : Type} [CommRing B] [Algebra ℝ B]
    (t : B) : Polynomial B →ₐ[ℝ] B :=
  (Polynomial.aeval t : Polynomial B →ₐ[B] B).restrictScalars ℝ

/-- Evaluation at the infinitesimal element of the dual-number algebra,
with scalars restricted to the real numbers. This auxiliary definition is deliberately unmarked. -/
def polynomialTangentEvaluation (B : Type) [CommRing B] [Algebra ℝ B] :
    Polynomial B →ₐ[ℝ] DualNumber B :=
  (Polynomial.aeval (DualNumber.eps : DualNumber B) :
    Polynomial B →ₐ[B] DualNumber B).restrictScalars ℝ

set_option backward.isDefEq.respectTransparency false in
/-- Polynomial curves into an affine real scheme over a coefficient algebra
are determined by their values at all nonnegative integers.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem affinePolynomialCurve_ext_of_natPoints {B : Type} [CommRing B] [Algebra ℝ B]
    {Z : Over S} [IsAffine Z.left] {v w : specOver ℝ (Polynomial B) ⟶ Z}
    (h : ∀ q : ℕ, specOverHom ℝ (polynomialEvaluation (q : B)) ≫ v =
      specOverHom ℝ (polynomialEvaluation (q : B)) ≫ w) : v = w := by
  let e := Scheme.ΓSpecIso (CommRingCat.of (Polynomial B))
  have he : v.left.appTop = w.left.appTop := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    apply e.commRingCatIsoToRingEquiv.injective
    change e.hom (v.left.appTop a) = e.hom (w.left.appTop a)
    apply sub_eq_zero.mp
    apply polynomial_eq_zero_of_eval_real_scalars _ (Set.range fun q : ℕ ↦ (q : ℝ))
      (Set.infinite_range_of_injective Nat.cast_injective)
    rintro _ ⟨q, rfl⟩
    rw [map_natCast, Polynomial.eval_sub]
    apply sub_eq_zero.mpr
    have hq := congrArg (fun p : specOver ℝ B ⟶ Z ↦
      (Scheme.ΓSpecIso (.of B)).hom (p.left.appTop a)) (h q)
    simp only [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at hq
    change ((Spec.map (CommRingCat.ofHom (polynomialEvaluation (q : B)).toRingHom)).appTop ≫
      (Scheme.ΓSpecIso (.of B)).hom) (v.left.appTop a) =
        ((Spec.map (CommRingCat.ofHom (polynomialEvaluation (q : B)).toRingHom)).appTop ≫
          (Scheme.ΓSpecIso (.of B)).hom) (w.left.appTop a) at hq
    rw [Scheme.ΓSpecIso_naturality] at hq
    exact hq
  apply Over.OverMorphism.ext
  apply (cancel_mono Z.left.toSpecΓ).mp
  rw [Scheme.toSpecΓ_naturality, Scheme.toSpecΓ_naturality, he]

theorem specOverHom_comp_of_comp {A B C : Type} [CommRing A] [CommRing B]
    [CommRing C] [Algebra ℝ A] [Algebra ℝ B] [Algebra ℝ C]
    (a : A →ₐ[ℝ] B) (b : B →ₐ[ℝ] C) :
    specOverHom ℝ b ≫ specOverHom ℝ a = specOverHom ℝ (b.comp a) := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom b.toRingHom) ≫ Spec.map (CommRingCat.ofHom a.toRingHom) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- A polynomial curve interpolating the powers of a point respects addition
of its parameters over the coefficient algebra.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem polynomialPowers_eval_add {B : Type} [CommRing B] [Algebra ℝ B]
    {K : Grp (Over S)} [IsAffine K.X.left] (x : specOver ℝ B ⟶ K.X)
    (v : specOver ℝ (Polynomial B) ⟶ K.X)
    (hv : ∀ q : ℕ, specOverHom ℝ (polynomialEvaluation (q : B)) ≫ v = x ^ q)
    (s t : B) : specOverHom ℝ (polynomialEvaluation (s + t)) ≫ v =
      (specOverHom ℝ (polynomialEvaluation s) ≫ v) *
        (specOverHom ℝ (polynomialEvaluation t) ≫ v) := by
  let E (r : B) := specOverHom ℝ (polynomialEvaluation r)
  let shift (r : B) : Polynomial B →ₐ[B] Polynomial B :=
    Polynomial.aeval (Polynomial.X + Polynomial.C r)
  let F (r : B) := specOverHom ℝ ((shift r).restrictScalars ℝ)
  let C : B →ₐ[ℝ] Polynomial B := IsScalarTower.toAlgHom ℝ B (Polynomial B)
  let c := specOverHom ℝ C
  have hshift (r u : B) : E r ≫ F u = E (r + u) := by
    change specOverHom ℝ (polynomialEvaluation r) ≫ specOverHom ℝ ((shift u).restrictScalars ℝ) = _
    rw [specOverHom_comp_of_comp]
    have h : (Polynomial.aeval r : Polynomial B →ₐ[B] B).comp (shift u) =
        Polynomial.aeval (r + u) := by
      apply Polynomial.algHom_ext
      simp [shift]
    have h' : (polynomialEvaluation r).comp ((shift u).restrictScalars ℝ) =
        polynomialEvaluation (r + u) := by
      apply AlgHom.ext
      intro p
      exact AlgHom.congr_fun h p
    rw [h']
  have hconst (r : B) (y : specOver ℝ B ⟶ K.X) : E r ≫ c ≫ y = y := by
    have h : (polynomialEvaluation r).comp C = AlgHom.id ℝ B := by
      ext b
      exact Polynomial.aeval_C r b
    have hid : specOverHom ℝ (AlgHom.id ℝ B) = 𝟙 (specOver ℝ B) := by
      apply Over.OverMorphism.ext
      change Spec.map (𝟙 (CommRingCat.of B)) = 𝟙 (Spec (CommRingCat.of B))
      exact Spec.map_id _
    change specOverHom ℝ (polynomialEvaluation r) ≫ specOverHom ℝ C ≫ y = y
    rw [← Category.assoc, specOverHom_comp_of_comp, h, hid, Category.id_comp]
  have hnat (q : ℕ) : F (q : B) ≫ v = v * (c ≫ (x ^ q)) := by
    apply affinePolynomialCurve_ext_of_natPoints
    intro j
    change E (j : B) ≫ F (q : B) ≫ v = E (j : B) ≫ (v * (c ≫ (x ^ q)))
    rw [← Category.assoc, hshift, ← Nat.cast_add, hv, MonObj.comp_mul, hv, hconst, pow_add]
  have hn (r : B) (q : ℕ) : E (r + (q : B)) ≫ v = (E r ≫ v) * x ^ q := by
    rw [← hshift, Category.assoc, hnat, MonObj.comp_mul, hconst]
  have htrans : F s ≫ v = (c ≫ E s ≫ v) * v := by
    apply affinePolynomialCurve_ext_of_natPoints
    intro q
    change E (q : B) ≫ F s ≫ v = E (q : B) ≫ ((c ≫ E s ≫ v) * v)
    rw [← Category.assoc, hshift, add_comm (q : B) s, hn, MonObj.comp_mul, hconst, hv]
  change E (s + t) ≫ v = (E s ≫ v) * (E t ≫ v)
  rw [add_comm s t, ← hshift, Category.assoc, htrans, MonObj.comp_mul, hconst]

set_option backward.isDefEq.respectTransparency false in
/-- Addition of parameters for polynomial powers is preserved after every
extension of the coefficient algebra.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem polynomialPowers_eval_add_after_baseChange {B D : Type} [CommRing B] [Algebra ℝ B]
    [CommRing D] [Algebra ℝ D] {K : Grp (Over S)} [IsAffine K.X.left]
    (x : specOver ℝ B ⟶ K.X) (v : specOver ℝ (Polynomial B) ⟶ K.X)
    (hv : ∀ q : ℕ, specOverHom ℝ (polynomialEvaluation (q : B)) ≫ v = x ^ q)
    (a : B →ₐ[ℝ] D) (s t : D) :
    let p (r : D) := specOverHom ℝ (Polynomial.aevalTower a r) ≫ v
    p (s + t) = p s * p t := by
  let w := specOverHom ℝ (Polynomial.mapAlgHom a) ≫ v
  let y := specOverHom ℝ a ≫ x
  have he (r : D) : specOverHom ℝ (polynomialEvaluation r) ≫ w =
      specOverHom ℝ (Polynomial.aevalTower a r) ≫ v := by
    have h : (polynomialEvaluation r).comp (Polynomial.mapAlgHom a) =
        Polynomial.aevalTower a r := by
      apply Polynomial.algHom_ext'
      · apply AlgHom.ext
        intro b
        change polynomialEvaluation r (Polynomial.mapAlgHom a (Polynomial.C b)) =
          Polynomial.aevalTower a r (Polynomial.C b)
        simp [polynomialEvaluation]
      · simp [polynomialEvaluation]
    change specOverHom ℝ (polynomialEvaluation r) ≫ specOverHom ℝ (Polynomial.mapAlgHom a) ≫ v = _
    rw [← Category.assoc, specOverHom_comp_of_comp, h]
  have hy (q : ℕ) : specOverHom ℝ (polynomialEvaluation (q : D)) ≫ w = y ^ q := by
    have h : Polynomial.aevalTower a (q : D) = a.comp (polynomialEvaluation (q : B)) := by
      apply Polynomial.algHom_ext'
      · apply AlgHom.ext
        intro b
        change Polynomial.aevalTower a (q : D) (Polynomial.C b) =
          a (polynomialEvaluation (q : B) (Polynomial.C b))
        simp [polynomialEvaluation]
      · simp [polynomialEvaluation]
    rw [he, h, ← specOverHom_comp_of_comp, Category.assoc, hv, MonObj.comp_pow]
  simpa only [he] using polynomialPowers_eval_add y w hy s t

set_option backward.isDefEq.respectTransparency false in
theorem exists_factor_of_polynomial_scalarPoints {B : Type} [CommRing B] [Algebra ℝ B]
    {Y Z : Over S} [IsAffine Z.left] (i : Y ⟶ Z) [IsClosedImmersion i.left]
    (v : specOver ℝ (Polynomial B) ⟶ Z) (s : Set ℝ) (hs : s.Infinite)
    (hv : ∀ t ∈ s, ∃ q : specOver ℝ B ⟶ Y,
      q ≫ i = specOverHom ℝ (polynomialEvaluation (algebraMap ℝ B t)) ≫ v) :
    ∃ g : specOver ℝ (Polynomial B) ⟶ Y, g ≫ i = v := by
  obtain ⟨hY, hi⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine i.left
  let := hY
  have hk : RingHom.ker i.left.appTop.hom ≤ RingHom.ker v.left.appTop.hom := by
    intro a ha
    change i.left.appTop a = 0 at ha
    change v.left.appTop a = 0
    let e := Scheme.ΓSpecIso (CommRingCat.of (Polynomial B))
    apply e.commRingCatIsoToRingEquiv.injective
    change e.hom (v.left.appTop a) = e.hom 0
    rw [map_zero e.hom.hom]
    apply polynomial_eq_zero_of_eval_real_scalars _ s hs
    intro t ht
    obtain ⟨q, hq⟩ := hv t ht
    have he := congrArg (fun p : specOver ℝ B ⟶ Z ↦
      (Scheme.ΓSpecIso (.of B)).hom (p.left.appTop a)) hq
    rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ha, map_zero,
      map_zero] at he
    change 0 = ((Spec.map (CommRingCat.ofHom
        (polynomialEvaluation (algebraMap ℝ B t)).toRingHom)).appTop ≫
      (Scheme.ΓSpecIso (.of B)).hom) (v.left.appTop a) at he
    rw [Scheme.ΓSpecIso_naturality] at he
    exact he.symm
  obtain ⟨g, hg⟩ := affine_factor_of_ker_le i.left hi v.left hk
  refine ⟨Over.homMk g ?_, Over.OverMorphism.ext hg⟩
  rw [← Over.w i, ← Category.assoc, hg, Over.w v]

set_option backward.isDefEq.respectTransparency false in
/-- A polynomial curve in an affine scheme factors through a closed
subscheme if its specializations at finite sums of square-zero parameters
factor through that subscheme over all coefficient algebras.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_affineFactor_of_polynomial_squareZeroPoints {B : Type} [CommRing B] [Algebra ℝ B]
    {Y Z : Over S} [IsAffine Z.left] (i : Y ⟶ Z) [IsClosedImmersion i.left]
    (v : specOver ℝ (Polynomial B) ⟶ Z)
    (hv : ∀ (D : Type) [CommRing D] [Algebra ℝ D] (a : B →ₐ[ℝ] D) (s : D),
      s ∈ AddSubmonoid.closure {t : D | t ^ 2 = 0} → ∃ q : specOver ℝ D ⟶ Y,
        q ≫ i = specOverHom ℝ (Polynomial.aevalTower a s) ≫ v) :
    ∃ g : specOver ℝ (Polynomial B) ⟶ Y, g ≫ i = v := by
  obtain ⟨hY, hi⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine i.left
  let := hY
  have hk : RingHom.ker i.left.appTop.hom ≤ RingHom.ker v.left.appTop.hom := by
    intro b hb
    change i.left.appTop b = 0 at hb
    change v.left.appTop b = 0
    let e := Scheme.ΓSpecIso (CommRingCat.of (Polynomial B))
    apply e.commRingCatIsoToRingEquiv.injective
    change e.hom (v.left.appTop b) = e.hom 0
    rw [map_zero e.hom.hom]
    apply polynomial_eq_zero_of_aeval_squareZeroSums
    intro D _ _ s hs
    let : Algebra ℝ D := ((algebraMap B D).comp (algebraMap ℝ B)).toAlgebra
    let : IsScalarTower ℝ B D := IsScalarTower.of_algebraMap_eq' rfl
    let a := IsScalarTower.toAlgHom ℝ B D
    obtain ⟨q, hq⟩ := hv D a s hs
    have he := congrArg (fun p : specOver ℝ D ⟶ Z ↦
      (Scheme.ΓSpecIso (.of D)).hom (p.left.appTop b)) hq
    rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hb, map_zero,
      map_zero] at he
    change 0 = ((Spec.map (CommRingCat.ofHom (Polynomial.aevalTower a s).toRingHom)).appTop ≫
      (Scheme.ΓSpecIso (.of D)).hom) (v.left.appTop b) at he
    rw [Scheme.ΓSpecIso_naturality] at he
    exact he.symm
  obtain ⟨g, hg⟩ := affine_factor_of_ker_le i.left hi v.left hk
  refine ⟨Over.homMk g ?_, Over.OverMorphism.ext hg⟩
  rw [← Over.w i, ← Category.assoc, hg, Over.w v]

local instance filtrationAlgebraOver (G : Grp (Over S)) : G.X.left.Over S := ⟨G.X.hom⟩
local instance filtrationAlgebraGrpObj (G : Grp (Over S)) :
    GrpObj (G.X.left.asOver S) := G.grp

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- A square-zero tangent point of a closed matrix group whose infinitesimal
matrix is nilpotent extends to its finite exponential curve in the same group.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_polynomialExp_of_nilpotentTangent {G : Grp (Over S)} {n : ℕ}
    (f : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion f.hom.hom.left]
    (B : Type) [CommRing B] [Algebra ℝ B]
    (y : specOver ℝ (DualNumber B) ⟶ G.X) (L : Matrix (Fin n) (Fin n) B) (d : ℕ)
    (hd : L ^ (d + 1) = 0)
    (hy : ∀ i k, (generalLinearPointHom G.X.left n (DualNumber B) f y) i k =
      ⟨(1 : Matrix (Fin n) (Fin n) B) i k, L i k⟩) :
    ∃ u : specOver ℝ (Polynomial B) ⟶ G.X, ∀ j : ℕ,
      (generalLinearPointHom G.X.left n (Polynomial B) f u).val.map
        (fun p ↦ p.coeff j) = algebraMap ℝ B ((j.factorial : ℝ)⁻¹) • L ^ j := by
  obtain ⟨E, hE⟩ := exists_matrixPolynomial_exp L d hd
  have hder := matrixPolynomial_exp_derivative E.val L hE
  let v : specOver ℝ (Polynomial B) ⟶ (GeneralLinear.groupScheme ℝ n).X :=
    (GeneralLinear.schemePointsMulEquiv n (Polynomial B)).symm E
  have hv : GeneralLinear.schemePointsMulEquiv n (Polynomial B) v = E :=
    MulEquiv.apply_symm_apply _ _
  let : IsAffine (GeneralLinear.groupScheme ℝ n).X.left := inferInstanceAs
    (IsAffine (Spec (.of (GeneralLinear.coordinateHopfAlgebra ℝ n))))
  obtain ⟨u, hu⟩ := exists_affineFactor_of_polynomial_squareZeroPoints f.hom.hom v (by
    intro D _ _ a s hs
    let : Algebra B D := a.toRingHom.toAlgebra
    let p (t : D) := specOverHom ℝ (Polynomial.aevalTower a t) ≫ v
    let ρ := generalLinearPointHom G.X.left n D f
    let eqv : (specOver ℝ D ⟶ (GeneralLinear.groupScheme ℝ n).X) ≃*
        Matrix.GeneralLinearGroup (Fin n) D := GeneralLinear.schemePointsMulEquiv n D
    have hEval (t : D) : (eqv (p t)).val =
        E.val.map (Polynomial.aeval t : Polynomial B →ₐ[B] D) := by
      have h := GeneralLinear.schemePointsMulEquiv_mapValue n (Polynomial B)
        (Polynomial.aevalTower a t) v
      change eqv (p t) = _ at h
      rw [hv] at h
      exact congrArg Units.val h
    have heval0 : (eqv (p 0)).val = 1 := by
      rw [hEval]
      have h0 := hE 0
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, pow_zero, one_smul] at h0
      apply Matrix.ext
      intro i k
      have hh := congrArg (fun M : Matrix (Fin n) (Fin n) B ↦ M i k) h0
      change (E.val i k).aeval (0 : D) = _
      rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero]
      change (E.val i k).coeff 0 = _ at hh
      rw [hh]
      by_cases h : i = k <;> simp [Matrix.one_apply, h]
    refine AddSubmonoid.closure_induction_right
      (motive := fun z _ ↦ ∃ q : specOver ℝ D ⟶ G.X, q ≫ f.hom.hom = p z) ?_ ?_ hs
    · refine ⟨1, eqv.injective (Units.ext ?_)⟩
      change (ρ 1).val = (eqv (p 0)).val
      rw [map_one, heval0]
      rfl
    · intro z _ t ht hz
      obtain ⟨q, hq⟩ := hz
      change t ^ 2 = 0 at ht
      let A : DualNumber B →ₐ[ℝ] D :=
        DualNumber.lift ⟨(a, t), (by simpa only [pow_two] using ht : t * t = 0),
          fun b ↦ Commute.all _ _⟩
      let w := specOverHom ℝ A ≫ y
      have hw : (ρ w).val = 1 + t • (algebraMap B D).mapMatrix L := by
        have h := GeneralLinear.schemePointsMulEquiv_mapValue n (DualNumber B)
          A (y ≫ f.hom.hom)
        change eqv (specOverHom ℝ A ≫ (y ≫ f.hom.hom)) = _ at h
        rw [← Category.assoc] at h
        change ρ w = _ at h
        apply Matrix.ext
        intro i k
        have h' := congrArg (fun M : Matrix.GeneralLinearGroup (Fin n) D ↦ M.val i k) h
        change (ρ w).val i k = A ((generalLinearPointHom G.X.left n (DualNumber B) f y) i k) at h'
        rw [h', hy, DualNumber.lift_apply_apply, Matrix.add_apply, Matrix.smul_apply]
        change a ((1 : Matrix (Fin n) (Fin n) B) i k) + a (L i k) * t =
          (1 : Matrix (Fin n) (Fin n) D) i k + t * a (L i k)
        rw [mul_comm (a (L i k)) t]
        by_cases hik : i = k <;> simp [Matrix.one_apply, hik]
      refine ⟨q * w, eqv.injective (Units.ext ?_)⟩
      change (ρ (q * w)).val = (eqv (p (z + t))).val
      rw [map_mul, Units.val_mul, hw, hEval (z + t),
        matrixPolynomial_eval_add_squareZero E.val L hder z t ht]
      have hq' : (ρ q).val = (eqv (p z)).val :=
        congrArg (fun p ↦ (eqv p).val) hq
      rw [hq', hEval])
  refine ⟨u, ?_⟩
  intro j
  change (GeneralLinear.schemePointsMulEquiv n (Polynomial B) (u ≫ f.hom.hom)).val.map _ = _
  rw [hu, hv]
  exact hE j

variable {G : Grp (Over S)} {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n)
  (m : Fin n → ℤ) (B : Type) [CommRing B] [Algebra ℝ B]

set_option backward.isDefEq.respectTransparency false in
/-- In a closed matrix group, a point with nilpotent deviation from the
identity admits a polynomial curve interpolating its nonnegative powers.
Its value at the square-zero parameter has the infinitesimal matrix logarithm.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_polynomialPowers_of_unipotentPoint_with_logarithm [IsClosedImmersion f.hom.hom.left]
    (x : specOver ℝ B ⟶ G.X) (d : ℕ)
    (hx : ((generalLinearPointHom G.X.left n B f x : Matrix (Fin n) (Fin n) B) - 1) ^ d = 0) :
    ∃ u : specOver ℝ (Polynomial B) ⟶ G.X,
      (∀ q : ℕ, specOverHom ℝ (polynomialEvaluation (q : B)) ≫ u = x ^ q) ∧
      let e := (Polynomial.aeval (DualNumber.eps : DualNumber B) : Polynomial B →ₐ[B] DualNumber B).restrictScalars ℝ
      let y := specOverHom ℝ e ≫ u
      specOverHom ℝ (TrivSqZeroExt.fstHom ℝ B B) ≫ y = 1 ∧
      ∀ i k, (generalLinearPointHom G.X.left n (DualNumber B) f y) i k =
        ⟨(1 : Matrix (Fin n) (Fin n) B) i k,
          unipotentMatrixLog d ((generalLinearPointHom G.X.left n B f x :
            Matrix (Fin n) (Fin n) B) - 1) i k⟩ := by
  let ρ := generalLinearPointHom G.X.left n B f
  obtain ⟨M, hM, hlog⟩ := exists_unipotentPolynomialPowers_with_logarithm (ρ x) d hx
  let v : specOver ℝ (Polynomial B) ⟶ (GeneralLinear.groupScheme ℝ n).X :=
    (GeneralLinear.schemePointsMulEquiv n (Polynomial B)).symm M
  have hMv : GeneralLinear.schemePointsMulEquiv n (Polynomial B) v = M :=
    MulEquiv.apply_symm_apply _ _
  have hv (q : ℕ) : specOverHom ℝ (polynomialEvaluation (q : B)) ≫ v =
      (x ^ q) ≫ f.hom.hom := by
    apply (GeneralLinear.schemePointsMulEquiv n B).injective
    have h := GeneralLinear.schemePointsMulEquiv_mapValue n (Polynomial B)
      (polynomialEvaluation (q : B)) v
    change GeneralLinear.schemePointsMulEquiv n B
      (specOverHom ℝ (polynomialEvaluation (q : B)) ≫ v) = _ at h
    change _ = ρ (x ^ q)
    rw [h, hMv, map_pow]
    exact hM q
  let : IsAffine (GeneralLinear.groupScheme ℝ n).X.left := inferInstanceAs
    (IsAffine (Spec (.of (GeneralLinear.coordinateHopfAlgebra ℝ n))))
  obtain ⟨u, hu⟩ := exists_factor_of_polynomial_scalarPoints f.hom.hom v
    (Set.range fun q : ℕ ↦ (q : ℝ)) (Set.infinite_range_of_injective Nat.cast_injective) (by
      rintro _ ⟨q, rfl⟩
      refine ⟨x ^ q, ?_⟩
      rw [map_natCast]
      exact (hv q).symm)
  have hnat (q : ℕ) : specOverHom ℝ (polynomialEvaluation (q : B)) ≫ u = x ^ q := by
    apply injective_generalLinearPointHom G.X.left n B f
    change GeneralLinear.schemePointsMulEquiv n B
      ((specOverHom ℝ (polynomialEvaluation (q : B)) ≫ u) ≫ f.hom.hom) = _
    rw [Category.assoc, hu, hv]
    rfl
  let e := (Polynomial.aeval (DualNumber.eps : DualNumber B) : Polynomial B →ₐ[B] DualNumber B).restrictScalars ℝ
  refine ⟨u, hnat, ?_, ?_⟩
  · have h0 : (TrivSqZeroExt.fstHom ℝ B B).comp e = polynomialEvaluation (0 : B) := by
      apply Polynomial.algHom_ext'
      · apply AlgHom.ext
        intro b
        change (Polynomial.aeval (DualNumber.eps : DualNumber B) (Polynomial.C b)).fst =
          Polynomial.aeval (0 : B) (Polynomial.C b)
        simp [TrivSqZeroExt.algebraMap_eq_inl]
      · change (Polynomial.aeval (DualNumber.eps : DualNumber B) (Polynomial.X : Polynomial B)).fst =
          Polynomial.aeval (0 : B) Polynomial.X
        simp
    change specOverHom ℝ (TrivSqZeroExt.fstHom ℝ B B) ≫ specOverHom ℝ e ≫ u = _
    rw [← Category.assoc, specOverHom_comp_of_comp, h0]
    simpa only [Nat.cast_zero, pow_zero] using hnat 0
  · try dsimp only
    intro i k
    have he := GeneralLinear.schemePointsMulEquiv_mapValue n (Polynomial B) e v
    change GeneralLinear.schemePointsMulEquiv n (DualNumber B) (specOverHom ℝ e ≫ v) = _ at he
    change (GeneralLinear.schemePointsMulEquiv n (DualNumber B)
      ((specOverHom ℝ e ≫ u) ≫ f.hom.hom)) i k = _
    rw [Category.assoc, hu, he, hMv]
    exact hlog i k

/-- In a closed matrix group, the nonnegative powers of a unipotent point
interpolate to a polynomial curve in the group.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_polynomialPowers_of_unipotentPoint [IsClosedImmersion f.hom.hom.left]
    (x : specOver ℝ B ⟶ G.X)
    (hx : IsNilpotent ((generalLinearPointHom G.X.left n B f x :
      Matrix (Fin n) (Fin n) B) - 1)) :
    ∃ u : specOver ℝ (Polynomial B) ⟶ G.X,
      ∀ q : ℕ, specOverHom ℝ (polynomialEvaluation (q : B)) ≫ u = x ^ q := by
  obtain ⟨d, hd⟩ := hx
  obtain ⟨u, hu, _⟩ := exists_polynomialPowers_of_unipotentPoint_with_logarithm f B x d hd
  exact ⟨u, hu⟩

section BaseChange

variable {D : Type} [CommRing D] [Algebra ℝ D] (a : B →ₐ[ℝ] D)

set_option backward.isDefEq.respectTransparency false in
theorem filtrationAlgebra_matrix_precomp (x : specOver ℝ B ⟶ G.X) :
    generalLinearPointHom G.X.left n D f (specOverHom ℝ a ≫ x) =
      Matrix.GeneralLinearGroup.map a.toRingHom (generalLinearPointHom G.X.left n B f x) := by
  change GeneralLinear.schemePointsMulEquiv n D ((specOverHom ℝ a ≫ x) ≫ f.hom.hom) =
    Matrix.GeneralLinearGroup.map a.toRingHom
      (GeneralLinear.schemePointsMulEquiv n B (x ≫ f.hom.hom))
  rw [Category.assoc]
  exact GeneralLinear.schemePointsMulEquiv_mapValue n B a (x ≫ f.hom.hom)

theorem filtrationAlgebra_entry_precomp (x : specOver ℝ B ⟶ G.X) (i j : Fin n) :
    (generalLinearPointHom G.X.left n D f (specOverHom ℝ a ≫ x)) i j =
      a ((generalLinearPointHom G.X.left n B f x) i j) := by
  rw [filtrationAlgebra_matrix_precomp f B a x]
  rfl


end BaseChange

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem polynomialPowerCurve_matrixODE [IsAffine G.X.left]
    (x : specOver ℝ B ⟶ G.X) (v : specOver ℝ (Polynomial B) ⟶ G.X)
    (hv : ∀ q : ℕ, specOverHom ℝ (polynomialEvaluation (q : B)) ≫ v = x ^ q)
    (L : Matrix (Fin n) (Fin n) B)
    (hlog : let e := (Polynomial.aeval (DualNumber.eps : DualNumber B) :
        Polynomial B →ₐ[B] DualNumber B).restrictScalars ℝ
      ∀ i k, ((generalLinearPointHom G.X.left n (DualNumber B) f
        (specOverHom ℝ e ≫ v)) i k).snd = L i k) :
    let M := (generalLinearPointHom G.X.left n (Polynomial B) f v :
      Matrix (Fin n) (Fin n) (Polynomial B))
    M.map (fun p ↦ p.coeff 0) = 1 ∧
      M.map Polynomial.derivative = M * L.map Polynomial.C := by
  let M := (generalLinearPointHom G.X.left n (Polynomial B) f v :
    Matrix (Fin n) (Fin n) (Polynomial B))
  have hzero : M.map (fun p ↦ p.coeff 0) = 1 := by
    have hv0 : specOverHom ℝ (polynomialEvaluation (0 : B)) ≫ v = 1 := by
      simpa only [Nat.cast_zero, pow_zero] using hv 0
    apply Matrix.ext
    intro i k
    have h := filtrationAlgebra_entry_precomp f (Polynomial B) (polynomialEvaluation (0 : B)) v i k
    rw [hv0, map_one] at h
    change (1 : Matrix (Fin n) (Fin n) B) i k = (M i k).eval 0 at h
    simpa only [Matrix.map_apply, Polynomial.coeff_zero_eq_eval_zero] using h.symm
  have hl (i k : Fin n) : ((M i k).aeval (DualNumber.eps : DualNumber B)).snd = L i k := by
    let e := (Polynomial.aeval (DualNumber.eps : DualNumber B) :
      Polynomial B →ₐ[B] DualNumber B).restrictScalars ℝ
    have h := filtrationAlgebra_entry_precomp f (Polynomial B) e v i k
    exact (congrArg (fun z : DualNumber B ↦ z.snd) h).symm.trans (hlog i k)
  let D := DualNumber (Polynomial B)
  let a : B →ₐ[ℝ] D := (Algebra.ofId B D).restrictScalars ℝ
  let s : D := TrivSqZeroExt.inl (Polynomial.X : Polynomial B)
  let t : D := DualNumber.eps
  have he (z : D) : Polynomial.aevalTower a z =
      (Polynomial.aeval z : Polynomial B →ₐ[B] D).restrictScalars ℝ := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro b
      change Polynomial.aevalTower a z (Polynomial.C b) = Polynomial.aeval z (Polynomial.C b)
      simp [a]
    · simp
  have h := polynomialPowers_eval_add_after_baseChange x v hv a s t
  dsimp only at h
  simp only [he] at h
  have h' := congrArg (generalLinearPointHom G.X.left n D f) h
  simp only [map_mul, filtrationAlgebra_matrix_precomp] at h'
  exact ⟨hzero, matrixPolynomial_derivative_of_eps_add M L hl
    (congrArg (fun z : Matrix.GeneralLinearGroup (Fin n) D ↦ (z : Matrix (Fin n) (Fin n) D)) h')⟩

/-- The matrix of a polynomial power curve is the finite exponential of
its infinitesimal matrix at the identity.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_polynomialPowerCurve_matrixExp [IsAffine G.X.left]
    (x : specOver ℝ B ⟶ G.X) (v : specOver ℝ (Polynomial B) ⟶ G.X)
    (hv : ∀ q : ℕ, specOverHom ℝ (polynomialEvaluation (q : B)) ≫ v = x ^ q)
    (L : Matrix (Fin n) (Fin n) B)
    (hlog : let e := (Polynomial.aeval (DualNumber.eps : DualNumber B) :
        Polynomial B →ₐ[B] DualNumber B).restrictScalars ℝ
      ∀ i k, ((generalLinearPointHom G.X.left n (DualNumber B) f
        (specOverHom ℝ e ≫ v)) i k).snd = L i k) :
    let M := (generalLinearPointHom G.X.left n (Polynomial B) f v :
      Matrix (Fin n) (Fin n) (Polynomial B))
    ∃ d : ℕ, L ^ d = 0 ∧ ∀ i k, M i k = ∑ j ∈ Finset.range d,
      Polynomial.monomial j ((algebraMap ℝ B ((j.factorial : ℝ)⁻¹) • L ^ j) i k) := by
  obtain ⟨hzero, hder⟩ := polynomialPowerCurve_matrixODE f B x v hv L hlog
  exact exists_matrixPolynomial_exp_of_derivative _ L hzero hder

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A tangent point with nilpotent infinitesimal matrix is the value at the
dual-number parameter of the polynomial power curve of a unique group point.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem existsUnique_point_of_nilpotentTangent [IsAffine G.X.left]
    [IsClosedImmersion f.hom.hom.left]
    (y : specOver ℝ (DualNumber B) ⟶ G.X) (L : Matrix (Fin n) (Fin n) B) (d : ℕ)
    (hd : L ^ (d + 1) = 0)
    (hy : ∀ i k, (generalLinearPointHom G.X.left n (DualNumber B) f y) i k =
      ⟨(1 : Matrix (Fin n) (Fin n) B) i k, L i k⟩) :
    let e := (Polynomial.aeval (DualNumber.eps : DualNumber B) :
      Polynomial B →ₐ[B] DualNumber B).restrictScalars ℝ
    ∃! x : specOver ℝ B ⟶ G.X, ∃ u : specOver ℝ (Polynomial B) ⟶ G.X,
      (∀ q : ℕ, specOverHom ℝ (polynomialEvaluation (q : B)) ≫ u = x ^ q) ∧
        specOverHom ℝ e ≫ u = y := by
  let e := (Polynomial.aeval (DualNumber.eps : DualNumber B) :
    Polynomial B →ₐ[B] DualNumber B).restrictScalars ℝ
  obtain ⟨u, hu⟩ := exists_polynomialExp_of_nilpotentTangent f B y L d hd hy
  let M := (generalLinearPointHom G.X.left n (Polynomial B) f u).val
  have hzero : M.map (fun p ↦ p.coeff 0) = 1 := by
    simpa only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, pow_zero, one_smul] using hu 0
  have hone : M.map (fun p ↦ p.coeff 1) = L := by
    simpa only [Nat.factorial_one, Nat.cast_one, inv_one, map_one, pow_one, one_smul] using hu 1
  have hder := matrixPolynomial_exp_derivative M L hu
  let p (t : B) := specOverHom ℝ (polynomialEvaluation t) ≫ u
  let ρ := generalLinearPointHom G.X.left n B f
  have heval (t : B) : (ρ (p t)).val = M.map (fun q ↦ q.eval t) := by
    apply Matrix.ext
    intro i k
    exact filtrationAlgebra_entry_precomp f (Polynomial B) (polynomialEvaluation t) u i k
  have hp0 : p 0 = 1 := by
    apply injective_generalLinearPointHom G.X.left n B f
    apply Units.ext
    change (ρ (p 0)).val = (ρ 1).val
    rw [heval, map_one, Units.val_one]
    simpa only [Polynomial.coeff_zero_eq_eval_zero] using hzero
  have hadd (s t : B) : p (s + t) = p s * p t := by
    apply injective_generalLinearPointHom G.X.left n B f
    apply Units.ext
    change (ρ (p (s + t))).val = (ρ (p s * p t)).val
    rw [map_mul, Units.val_mul, heval, heval, heval]
    exact matrixPolynomial_eval_add M L hzero hder s t
  have hnat (q : ℕ) : p q = p 1 ^ q := by
    induction q with
    | zero => simpa only [Nat.cast_zero, pow_zero] using hp0
    | succ q ih => rw [Nat.cast_succ, hadd, ih, pow_succ]
  have heps : specOverHom ℝ e ≫ u = y := by
    apply injective_generalLinearPointHom G.X.left n (DualNumber B) f
    apply Units.ext
    apply Matrix.ext
    intro i k
    rw [filtrationAlgebra_entry_precomp f (Polynomial B) e u i k, hy]
    change (M i k).aeval (DualNumber.eps : DualNumber B) = _
    rw [polynomial_aeval_eps_eq_coeff]
    exact congrArg₂ (fun a b : B ↦ (⟨a, b⟩ : DualNumber B))
      (congrArg (fun A : Matrix (Fin n) (Fin n) B ↦ A i k) hzero)
      (congrArg (fun A : Matrix (Fin n) (Fin n) B ↦ A i k) hone)
  dsimp only
  refine ⟨p 1, ⟨u, hnat, heps⟩, ?_⟩
  rintro z ⟨w, hw, hew⟩
  have hlog (i k : Fin n) :
      ((generalLinearPointHom G.X.left n (DualNumber B) f (specOverHom ℝ e ≫ w)) i k).snd = L i k := by
    rw [hew, hy]
    rfl
  obtain ⟨hw0, hwd⟩ := polynomialPowerCurve_matrixODE f B z w hw L hlog
  have hwu : w = u := injective_generalLinearPointHom G.X.left n (Polynomial B) f
    (Units.ext (matrixPolynomial_eq_of_derivative _ M L (hw0.trans hzero.symm) hwd hder))
  have h := (hw 1).symm
  simpa only [hwu, Nat.cast_one, pow_one] using h


end Langlands.RealCoveringGroups
