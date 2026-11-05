import LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationCoordinateAction

/-!
# Connectedness and smoothness of the specialization kernel

The home entry is `unitary_shimura.cocharacter_conjugation`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite TauCeti
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgHomPointsPresheaf Langlands.Tori
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR


attribute [local instance] filtrationSchemeGammaAlgebra filtrationSchemeOver filtrationSchemeGrpObj

variable {G : Grp (Over S)} {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n)
  (m : Fin n → ℤ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem geometricallyConnected_of_polynomialCurves {K : Grp (Over S)}
    (hcurves : ∀ (B : Type) [Field B] [Algebra ℝ B] (x : specOver ℝ B ⟶ K.X),
      ∃ v : specOver ℝ (Polynomial B) ⟶ K.X,
        specOverHom ℝ ((Polynomial.aeval (0 : B) : Polynomial B →ₐ[B] B).restrictScalars ℝ) ≫ v = 1 ∧
        specOverHom ℝ ((Polynomial.aeval (1 : B) : Polynomial B →ₐ[B] B).restrictScalars ℝ) ≫ v = x) :
    GeometricallyConnected K.X.hom := by
  refine ⟨?_⟩
  intro F _ a Y fst snd h
  let : Algebra ℝ F := (Spec.preimage a).hom.toAlgebra
  have ha : (specOver ℝ F).hom = a := Spec.map_preimage a
  let eF : specOver ℝ F ⟶ K.X := 1
  have he : eF.left ≫ K.X.hom = 𝟙 _ ≫ a := by rw [Over.w eF, ha, Category.id_comp]
  let e : Spec (.of F) ⟶ Y := h.lift eF.left (𝟙 _) he
  have hefst : e ≫ fst = eF.left := h.lift_fst _ _ _
  have hesnd : e ≫ snd = 𝟙 _ := h.lift_snd _ _ _
  refine connectedSpace_iff_connectedComponent.mpr
    ⟨e (IsLocalRing.closedPoint F), Set.eq_univ_of_univ_subset ?_⟩
  intro x _
  let B := Y.residueField x
  let : Field B := inferInstanceAs (Field (Y.residueField x))
  let j : Spec (.of B) ⟶ Spec (.of F) := Y.fromSpecResidueField x ≫ snd
  let : Algebra ℝ B := (Spec.preimage (j ≫ a)).hom.toAlgebra
  have hj : (specOver ℝ B).hom = j ≫ a := Spec.map_preimage _
  let j' : specOver ℝ B ⟶ specOver ℝ F := Over.homMk j (by rw [ha, hj])
  have hxbase : (Y.fromSpecResidueField x ≫ fst) ≫ K.X.hom = (specOver ℝ B).hom := by
    rw [Category.assoc, h.w, ← Category.assoc, hj]
  let x' : specOver ℝ B ⟶ K.X := Over.homMk (Y.fromSpecResidueField x ≫ fst) hxbase
  obtain ⟨v, h0, h1⟩ := hcurves B x'
  let c : Spec (.of (Polynomial B)) ⟶ Spec (.of B) :=
    Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B))
  have hpoly : (specOver ℝ (Polynomial B)).hom = c ≫ (specOver ℝ B).hom := by
    change Spec.map (CommRingCat.ofHom (algebraMap ℝ (Polynomial B))) =
      Spec.map (CommRingCat.ofHom Polynomial.C) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℝ B))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have hbase : v.left ≫ K.X.hom = (c ≫ j) ≫ a := by
    calc
      _ = c ≫ (j ≫ a) := by rw [Over.w v, hpoly, hj]
      _ = _ := (Category.assoc c j a).symm
  let z : Spec (.of (Polynomial B)) ⟶ Y := h.lift v.left (c ≫ j) hbase
  have hzfst : z ≫ fst = v.left := h.lift_fst _ _ _
  have hzsnd : z ≫ snd = c ≫ j := h.lift_snd _ _ _
  let ev (t : B) := specOverHom ℝ
    ((Polynomial.aeval t : Polynomial B →ₐ[B] B).restrictScalars ℝ)
  have heval (t : B) : (ev t).left ≫ c = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom (Polynomial.aeval t).toRingHom) ≫
      Spec.map (CommRingCat.ofHom Polynomial.C) = 𝟙 _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hC : (Polynomial.aeval t : Polynomial B →ₐ[B] B).toRingHom.comp
        Polynomial.C = RingHom.id B := by
      ext b
      change (Polynomial.aeval t : Polynomial B →ₐ[B] B) (Polynomial.C b) = b
      simp only [Polynomial.aeval_C, Algebra.algebraMap_self_apply]
    rw [hC]
    exact Spec.map_id _
  have hz0 : (ev 0).left ≫ z = j ≫ e := by
    apply h.hom_ext
    · simp only [Category.assoc, hzfst, hefst]
      have h0' : (ev 0).left ≫ v.left = (1 : specOver ℝ B ⟶ K.X).left :=
        congrArg Over.Hom.left h0
      have hj' : j ≫ eF.left = (1 : specOver ℝ B ⟶ K.X).left :=
        congrArg Over.Hom.left (MonObj.comp_one j')
      exact h0'.trans hj'.symm
    · simp only [Category.assoc, hzsnd, hesnd, Category.comp_id]
      rw [← Category.assoc, heval, Category.id_comp]
  have hz1 : (ev 1).left ≫ z = Y.fromSpecResidueField x := by
    apply h.hom_ext
    · rw [Category.assoc, hzfst]
      exact congrArg Over.Hom.left h1
    · rw [Category.assoc, hzsnd, ← Category.assoc, heval, Category.id_comp]
  have hzpre : _root_.IsPreconnected (Set.range z) := isPreconnected_range z.continuous
  have hzmem0 : e (IsLocalRing.closedPoint F) ∈ Set.range z := by
    refine ⟨(ev 0).left (IsLocalRing.closedPoint B), ?_⟩
    change ((ev 0).left ≫ z) (IsLocalRing.closedPoint B) = _
    rw [hz0]
    exact congrArg (fun q : Spec (.of F) ↦ e q) (Subsingleton.elim _ _)
  have hzmem1 : x ∈ Set.range z := by
    refine ⟨(ev 1).left (IsLocalRing.closedPoint B), ?_⟩
    change ((ev 1).left ≫ z) (IsLocalRing.closedPoint B) = x
    rw [hz1]
    exact Scheme.fromSpecResidueField_apply x (IsLocalRing.closedPoint (Y.residueField x))
  exact (hzpre.subset_connectedComponent hzmem0) hzmem1

set_option backward.isDefEq.respectTransparency false in
/-- The specialization kernel is geometrically connected. Over each field
base change, residue-field points are joined to the identity by polynomial
conjugation curves in the kernel.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem specializationKernel_geometricallyConnected [IsAffine G.X.left]
    [IsClosedImmersion f.hom.hom.left] (P : Subobject G)
    (hP : IsClosedSubgroupScheme G P)
    (hpoints : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f m B)
    (c : 𝔾ₘ RR ⟶ G)
    (hc : ∀ u : ℝˣ, (generalLinearRealPointHom G.X.left n f (cocharacterRealMap c u) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ)))
    (r : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))
    (hr : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
        (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i k : Fin n),
        (generalLinearPointHom G.X.left n B f (x ≫ (r ≫ P.arrow).hom.hom)) i k =
          if m i = m k then (generalLinearPointHom G.X.left n B f (x ≫ P.arrow.hom.hom)) i k else 0) :
    let U := equalizerSubobject r (0 : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))
    GeometricallyConnected (U : Grp (Over S)).X.hom := by
  apply geometricallyConnected_of_polynomialCurves
  intro B _ _ x
  obtain ⟨v, h0, h1, _⟩ :=
    exists_specializationKernel_conjugationCurve f m P hP hpoints c hc r hr B x
  exact ⟨v, h0, h1⟩

open scoped BigOperators in
/-- A matrix agreeing with the identity at every entry whose row weight is
at most its column weight differs from the identity by a nilpotent matrix.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem isNilpotent_matrix_sub_one_of_weight_le {B : Type} [CommRing B]
    (m : Fin n → ℤ) (M : Matrix (Fin n) (Fin n) B)
    (h : ∀ i k, m i ≤ m k → M i k = (1 : Matrix (Fin n) (Fin n) B) i k) :
    IsNilpotent (M - 1) := by
  let b (i : Fin n) := -m i
  let Y := M - 1
  have hb : Y.BlockTriangular b := by
    intro i k hik
    change M i k - (1 : Matrix (Fin n) (Fin n) B) i k = 0
    rw [h i k (neg_lt_neg_iff.mp hik).le, sub_self]
  have hblocks (a : ℤ) : Y.toSquareBlock b a = 0 := by
    apply Matrix.ext
    intro i k
    change M i k - (1 : Matrix (Fin n) (Fin n) B) i k = 0
    have he : -m i = -m k := i.property.trans k.property.symm
    rw [h i k (neg_inj.mp he).le, sub_self]
  let degree := ∑ a ∈ Finset.image b Finset.univ, Fintype.card {i : Fin n // b i = a}
  have hc : Y.charpoly = (Polynomial.X : Polynomial B) ^ degree := by
    rw [hb.charpoly]
    simp only [hblocks, Matrix.charpoly_zero, Finset.prod_pow_eq_pow_sum, degree]
  refine ⟨degree, ?_⟩
  simpa only [hc, Polynomial.aeval_X_pow] using Matrix.aeval_self_charpoly Y

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- Every point of the specialization kernel lies on a polynomial curve
in the kernel whose values at nonnegative integers are its powers. This
curve is unique and respects addition after every change of coefficients.
At the square-zero parameter it gives a tangent point with the truncated
matrix logarithm for every valid nilpotence bound. Its polynomial matrix is
the finite exponential of that logarithm.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_specializationKernel_polynomialPowers [IsAffine G.X.left]
    [IsClosedImmersion f.hom.hom.left] (P : Subobject G)
    (hP : IsClosedSubgroupScheme G P)
    (hpoints : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f m B)
    (r : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))
    (hr : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
        (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i k : Fin n),
        (generalLinearPointHom G.X.left n B f (x ≫ (r ≫ P.arrow).hom.hom)) i k =
          if m i = m k then (generalLinearPointHom G.X.left n B f (x ≫ P.arrow.hom.hom)) i k else 0)
    (B : Type) [CommRing B] [Algebra ℝ B] :
    let K := (P : Grp (Over S))
    let U := equalizerSubobject r (0 : K ⟶ K)
    let j := U.arrow.hom.hom ≫ P.arrow.hom.hom
    ∀ x : specOver ℝ B ⟶ (U : Grp (Over S)).X,
      let N := (generalLinearPointHom G.X.left n B f (x ≫ j) : Matrix (Fin n) (Fin n) B) - 1
      ∃! v : specOver ℝ (Polynomial B) ⟶ (U : Grp (Over S)).X,
        (∀ q : ℕ, specOverHom ℝ ((Polynomial.aeval (q : B) : Polynomial B →ₐ[B] B).restrictScalars ℝ) ≫
          v = x ^ q) ∧
        (∀ (D : Type) [CommRing D] [Algebra ℝ D] (a : B →ₐ[ℝ] D) (s t : D),
          let p (z : D) := specOverHom ℝ (Polynomial.aevalTower a z) ≫ v
          p (s + t) = p s * p t) ∧
        ∀ (d : ℕ), N ^ d = 0 →
          let e := (Polynomial.aeval (DualNumber.eps : DualNumber B) :
            Polynomial B →ₐ[B] DualNumber B).restrictScalars ℝ
          let y := specOverHom ℝ e ≫ v
          specOverHom ℝ (TrivSqZeroExt.fstHom ℝ B B) ≫ y = 1 ∧
          (∀ i k, (generalLinearPointHom G.X.left n (DualNumber B) f (y ≫ j)) i k =
            ⟨(1 : Matrix (Fin n) (Fin n) B) i k, unipotentMatrixLog d N i k⟩) ∧
          let L := unipotentMatrixLog d N
          let M := (generalLinearPointHom G.X.left n (Polynomial B) f (v ≫ j) :
            Matrix (Fin n) (Fin n) (Polynomial B))
          ∃ b : ℕ, L ^ b = 0 ∧ ∀ i k, M i k = ∑ l ∈ Finset.range b,
            Polynomial.monomial l ((algebraMap ℝ B ((l.factorial : ℝ)⁻¹) • L ^ l) i k) := by
  let K := (P : Grp (Over S))
  let U := equalizerSubobject r (0 : K ⟶ K)
  let i := U.arrow ≫ P.arrow ≫ f
  obtain ⟨hU, _, hkernel⟩ := cocharacterFiltrationScheme_specializationKernel f m P hP hpoints r hr
  let : IsClosedImmersion U.arrow.hom.hom.left := hU
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsClosedImmersion i.hom.hom.left := by
    change IsClosedImmersion (U.arrow.hom.hom.left ≫ P.arrow.hom.hom.left ≫ f.hom.hom.left)
    infer_instance
  let : IsAffine (U : Grp (Over S)).X.left := isAffine_of_isAffineHom
    (U.arrow.hom.hom.left ≫ P.arrow.hom.hom.left)
  have hmatrix (D : Type) [CommRing D] [Algebra ℝ D] (y : specOver ℝ D ⟶ (U : Grp (Over S)).X) :
      generalLinearPointHom (U : Grp (Over S)).X.left n D i y =
        generalLinearPointHom G.X.left n D f (y ≫ U.arrow.hom.hom ≫ P.arrow.hom.hom) := by
    change GeneralLinear.schemePointsMulEquiv n D (y ≫ i.hom.hom) =
      GeneralLinear.schemePointsMulEquiv n D ((y ≫ U.arrow.hom.hom ≫ P.arrow.hom.hom) ≫ f.hom.hom)
    simp only [i, Grp.comp_hom_hom, Category.assoc]
  dsimp only
  intro x
  have hxNil : IsNilpotent ((generalLinearPointHom (U : Grp (Over S)).X.left n B i x :
      Matrix (Fin n) (Fin n) B) - 1) := by
    rw [hmatrix]
    apply isNilpotent_matrix_sub_one_of_weight_le m
    have hx : x ≫ U.arrow.hom.hom ∈ subgroupSchemePoints K U (specOver ℝ B) :=
      (mem_subgroupSchemePoints_iff K U _ _).mpr ⟨x, rfl⟩
    intro j k hjk
    simpa only [Category.assoc] using (hkernel B (x ≫ U.arrow.hom.hom)).mp hx j k hjk
  obtain ⟨v, hv⟩ := exists_polynomialPowers_of_unipotentPoint i B x hxNil
  refine ⟨v, ⟨hv, ?_, ?_⟩, ?_⟩
  · intro D _ _ a s t
    exact polynomialPowers_eval_add_after_baseChange x v hv a s t
  · intro d hd
    have hnil : ((generalLinearPointHom (U : Grp (Over S)).X.left n B i x :
        Matrix (Fin n) (Fin n) B) - 1) ^ d = 0 := by
      rw [hmatrix]
      simpa only [Category.assoc] using hd
    obtain ⟨w, hw, hl⟩ := exists_polynomialPowers_of_unipotentPoint_with_logarithm i B x d hnil
    have heq : w = v := affinePolynomialCurve_ext_of_natPoints (fun q ↦ (hw q).trans (hv q).symm)
    rw [heq] at hl
    refine ⟨hl.1, ?_, ?_⟩
    · simpa only [hmatrix, Category.assoc] using hl.2
    · let L := unipotentMatrixLog d ((generalLinearPointHom (U : Grp (Over S)).X.left n B i x :
          Matrix (Fin n) (Fin n) B) - 1)
      have he := exists_polynomialPowerCurve_matrixExp i B x v hv L
        (fun j k ↦ congrArg (fun z : DualNumber B ↦ z.snd) (hl.2 j k))
      simpa only [L, hmatrix, Category.assoc] using he
  · intro w hw
    exact affinePolynomialCurve_ext_of_natPoints (fun q ↦ (hw.1 q).trans (hv q).symm)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- Every tangent point at the identity of the specialization kernel has
nilpotent matrix derivative, and its finite exponential curve lies in the kernel.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_specializationKernel_tangentExponential {G : Grp (Over S)} {n : ℕ}
    (f : G ⟶ GeneralLinear.groupScheme ℝ n) (m : Fin n → ℤ) [IsAffine G.X.left]
    [IsClosedImmersion f.hom.hom.left] (P : Subobject G)
    (hP : IsClosedSubgroupScheme G P)
    (hpoints : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f m B)
    (r : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))
    (hr : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
        (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i k : Fin n),
        (generalLinearPointHom G.X.left n B f (x ≫ (r ≫ P.arrow).hom.hom)) i k =
          if m i = m k then (generalLinearPointHom G.X.left n B f (x ≫ P.arrow.hom.hom)) i k else 0)
    (B : Type) [CommRing B] [Algebra ℝ B] :
    let K := (P : Grp (Over S))
    let U := equalizerSubobject r (0 : K ⟶ K)
    let j := U.arrow.hom.hom ≫ P.arrow.hom.hom
    ∀ (y : specOver ℝ (DualNumber B) ⟶ (U : Grp (Over S)).X)
      (L : Matrix (Fin n) (Fin n) B),
      (∀ a b, (generalLinearPointHom G.X.left n (DualNumber B) f (y ≫ j)) a b =
        ⟨(1 : Matrix (Fin n) (Fin n) B) a b, L a b⟩) →
      IsNilpotent L ∧ ∃ u : specOver ℝ (Polynomial B) ⟶ (U : Grp (Over S)).X, ∀ q : ℕ,
        (generalLinearPointHom G.X.left n (Polynomial B) f (u ≫ j)).val.map
          (fun p ↦ p.coeff q) = algebraMap ℝ B ((q.factorial : ℝ)⁻¹) • L ^ q := by
  let K := (P : Grp (Over S))
  let U := equalizerSubobject r (0 : K ⟶ K)
  let i := U.arrow ≫ P.arrow ≫ f
  obtain ⟨hU, _, hkernel⟩ := cocharacterFiltrationScheme_specializationKernel f m P hP hpoints r hr
  let : IsClosedImmersion U.arrow.hom.hom.left := hU
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsClosedImmersion i.hom.hom.left := by
    change IsClosedImmersion (U.arrow.hom.hom.left ≫ P.arrow.hom.hom.left ≫ f.hom.hom.left)
    infer_instance
  have hmatrix (D : Type) [CommRing D] [Algebra ℝ D] (y : specOver ℝ D ⟶ (U : Grp (Over S)).X) :
      generalLinearPointHom (U : Grp (Over S)).X.left n D i y =
        generalLinearPointHom G.X.left n D f (y ≫ U.arrow.hom.hom ≫ P.arrow.hom.hom) := by
    change GeneralLinear.schemePointsMulEquiv n D (y ≫ i.hom.hom) =
      GeneralLinear.schemePointsMulEquiv n D ((y ≫ U.arrow.hom.hom ≫ P.arrow.hom.hom) ≫ f.hom.hom)
    simp only [i, Grp.comp_hom_hom, Category.assoc]
  dsimp only
  intro y L hy
  have hmem : y ≫ U.arrow.hom.hom ∈ subgroupSchemePoints K U (specOver ℝ (DualNumber B)) :=
    (mem_subgroupSchemePoints_iff K U _ _).mpr ⟨y, rfl⟩
  have hzero (a b : Fin n) (hab : m a ≤ m b) : L a b = 0 := by
    have h := (hkernel (DualNumber B) (y ≫ U.arrow.hom.hom)).mp hmem a b hab
    have he := congrArg (fun z : DualNumber B ↦ z.snd) h
    have hOne : ((1 : Matrix (Fin n) (Fin n) (DualNumber B)) a b).snd = 0 := by
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    rw [hOne] at he
    have hy' : (generalLinearPointHom G.X.left n (DualNumber B) f
        (y ≫ U.arrow.hom.hom ≫ P.arrow.hom.hom)) a b =
        ⟨(1 : Matrix (Fin n) (Fin n) B) a b, L a b⟩ := by
      simpa only [Category.assoc] using hy a b
    simpa only [Category.assoc, hy', TrivSqZeroExt.snd_mk] using he
  have hn : IsNilpotent L := by
    have h := isNilpotent_matrix_sub_one_of_weight_le m (1 + L) (fun a b hab ↦ by
      rw [Matrix.add_apply, hzero a b hab, add_zero])
    rwa [add_comm, add_sub_cancel_right] at h
  obtain ⟨d, hd⟩ := hn
  obtain ⟨u, hu⟩ := exists_polynomialExp_of_nilpotentTangent i B y L d
    (pow_eq_zero_of_le (Nat.le_succ _) hd) (by
      intro a b
      rw [hmatrix]
      simpa only [Category.assoc] using hy a b)
  refine ⟨⟨d, hd⟩, u, fun q ↦ ?_⟩
  simpa only [hmatrix, Category.assoc] using hu q

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- Every tangent point at the identity of the specialization kernel is the
value at the dual-number parameter of the power curve of a unique kernel point.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem existsUnique_specializationKernel_point_of_tangent {G : Grp (Over S)} {n : ℕ}
    (f : G ⟶ GeneralLinear.groupScheme ℝ n) (m : Fin n → ℤ) [IsAffine G.X.left]
    [IsClosedImmersion f.hom.hom.left] (P : Subobject G)
    (hP : IsClosedSubgroupScheme G P)
    (hpoints : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f m B)
    (r : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))
    (hr : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
        (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i k : Fin n),
        (generalLinearPointHom G.X.left n B f (x ≫ (r ≫ P.arrow).hom.hom)) i k =
          if m i = m k then (generalLinearPointHom G.X.left n B f (x ≫ P.arrow.hom.hom)) i k else 0)
    (B : Type) [CommRing B] [Algebra ℝ B] :
    let K := (P : Grp (Over S))
    let U := (equalizerSubobject r (0 : K ⟶ K) : Grp (Over S))
    ∀ y : specOver ℝ (DualNumber B) ⟶ U.X,
      specOverHom ℝ (TrivSqZeroExt.fstHom ℝ B B) ≫ y = 1 →
      ∃! x : specOver ℝ B ⟶ U.X, ∃ u : specOver ℝ (Polynomial B) ⟶ U.X,
        (∀ q : ℕ, specOverHom ℝ ((Polynomial.aeval (q : B) :
          Polynomial B →ₐ[B] B).restrictScalars ℝ) ≫ u = x ^ q) ∧
        specOverHom ℝ ((Polynomial.aeval (DualNumber.eps : DualNumber B) :
          Polynomial B →ₐ[B] DualNumber B).restrictScalars ℝ) ≫ u = y := by
  let K := (P : Grp (Over S))
  let U := equalizerSubobject r (0 : K ⟶ K)
  let i := U.arrow ≫ P.arrow ≫ f
  obtain ⟨hU, _, _⟩ := cocharacterFiltrationScheme_specializationKernel f m P hP hpoints r hr
  let : IsClosedImmersion U.arrow.hom.hom.left := hU
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsClosedImmersion i.hom.hom.left := by
    change IsClosedImmersion (U.arrow.hom.hom.left ≫ P.arrow.hom.hom.left ≫ f.hom.hom.left)
    infer_instance
  let : IsAffine (U : Grp (Over S)).X.left := isAffine_of_isAffineHom
    (U.arrow.hom.hom.left ≫ P.arrow.hom.hom.left)
  dsimp only
  intro y hy
  let M := (generalLinearPointHom (U : Grp (Over S)).X.left n (DualNumber B) i y).val
  let L := M.map TrivSqZeroExt.snd
  have hf := GeneralLinear.schemePointsMulEquiv_mapValue n (DualNumber B)
    (TrivSqZeroExt.fstHom ℝ B B) (y ≫ i.hom.hom)
  change GeneralLinear.schemePointsMulEquiv n B
    (specOverHom ℝ (TrivSqZeroExt.fstHom ℝ B B) ≫ y ≫ i.hom.hom) = _ at hf
  rw [← Category.assoc, hy] at hf
  change generalLinearPointHom (U : Grp (Over S)).X.left n B i 1 = _ at hf
  rw [map_one] at hf
  have hM (a b : Fin n) : M a b = ⟨(1 : Matrix (Fin n) (Fin n) B) a b, L a b⟩ := by
    apply TrivSqZeroExt.ext
    · exact (congrArg (fun A : Matrix.GeneralLinearGroup (Fin n) B ↦ A.val a b) hf).symm
    · rfl
  have hambient (a b : Fin n) :
      (generalLinearPointHom G.X.left n (DualNumber B) f
        (y ≫ U.arrow.hom.hom ≫ P.arrow.hom.hom)) a b =
        ⟨(1 : Matrix (Fin n) (Fin n) B) a b, L a b⟩ := by
    have h := hM a b
    change (GeneralLinear.schemePointsMulEquiv n (DualNumber B) (y ≫ i.hom.hom)) a b = _ at h
    change (GeneralLinear.schemePointsMulEquiv n (DualNumber B)
      ((y ≫ U.arrow.hom.hom ≫ P.arrow.hom.hom) ≫ f.hom.hom)) a b = _
    simpa only [i, Grp.comp_hom_hom, Category.assoc] using h
  obtain ⟨d, hd⟩ := (exists_specializationKernel_tangentExponential
    f m P hP hpoints r hr B y L hambient).1
  exact existsUnique_point_of_nilpotentTangent i B y L d
    (pow_eq_zero_of_le (Nat.le_succ _) hd) hM

private def powerEvaluation {B : Type} [CommRing B] [Algebra ℝ B] (s : B) : Polynomial B →ₐ[ℝ] B :=
  (Polynomial.aeval s : Polynomial B →ₐ[B] B).restrictScalars ℝ

private def powerTangentEvaluation (B : Type) [CommRing B] [Algebra ℝ B] : Polynomial B →ₐ[ℝ] DualNumber B :=
  (Polynomial.aeval (DualNumber.eps : DualNumber B) : Polynomial B →ₐ[B] DualNumber B).restrictScalars ℝ

set_option backward.isDefEq.respectTransparency false in
private theorem polynomialPowerCurve_tangent_baseChange {B D : Type} [CommRing B] [CommRing D]
    [Algebra ℝ B] [Algebra ℝ D] {K : Grp (Over S)}
    (a : B →ₐ[ℝ] D) (x : specOver ℝ B ⟶ K.X) (u : specOver ℝ (Polynomial B) ⟶ K.X)
    (hu : ∀ q : ℕ, specOverHom ℝ (powerEvaluation (q : B)) ≫ u = x ^ q) :
    let w := specOverHom ℝ (Polynomial.mapAlgHom a) ≫ u
    (∀ q : ℕ, specOverHom ℝ (powerEvaluation (q : D)) ≫ w = (specOverHom ℝ a ≫ x) ^ q) ∧
      specOverHom ℝ (powerTangentEvaluation D) ≫ w =
        specOverHom ℝ (dualNumberBaseChange a 1) ≫ specOverHom ℝ (powerTangentEvaluation B) ≫ u := by
  dsimp only
  constructor
  · intro q
    have he : (powerEvaluation (q : D)).comp (Polynomial.mapAlgHom a) = a.comp (powerEvaluation (q : B)) := by
      apply Polynomial.algHom_ext'
      · apply AlgHom.ext
        intro b
        change powerEvaluation (q : D) (Polynomial.mapAlgHom a (Polynomial.C b)) =
          a (powerEvaluation (q : B) (Polynomial.C b))
        simp [powerEvaluation]
      · simp [powerEvaluation]
    rw [specOverHom_comp_assoc, he, ← specOverHom_comp_assoc, hu, MonObj.comp_pow]
  · have he : (powerTangentEvaluation D).comp (Polynomial.mapAlgHom a) =
        (dualNumberBaseChange a 1).comp (powerTangentEvaluation B) := by
      apply Polynomial.algHom_ext'
      · apply AlgHom.ext
        intro b
        change powerTangentEvaluation D (Polynomial.mapAlgHom a (Polynomial.C b)) =
          dualNumberBaseChange a 1 (powerTangentEvaluation B (Polynomial.C b))
        simp [powerTangentEvaluation, TrivSqZeroExt.algebraMap_eq_inl, dualNumberBaseChange_apply]
        rfl
      · change powerTangentEvaluation D (Polynomial.mapAlgHom a Polynomial.X) =
          dualNumberBaseChange a 1 (powerTangentEvaluation B Polynomial.X)
        simp only [Polynomial.coe_mapAlgHom, Polynomial.map_X, powerTangentEvaluation,
          AlgHom.restrictScalars_apply, Polynomial.aeval_X, dualNumberBaseChange_apply]
        change (⟨0, 1⟩ : DualNumber D) = ⟨a 0, 1 * a 1⟩
        simp only [map_zero, map_one, mul_one]
    rw [specOverHom_comp_assoc, he, ← specOverHom_comp_assoc]

private theorem exists_lift_augmented_dualNumber {A B D : Type*} [CommRing A] [CommRing B] [CommRing D]
    [Algebra ℝ A] [Algebra ℝ B] [Algebra ℝ D] (e : A →ₐ[ℝ] ℝ)
    (a : D →ₐ[ℝ] B) (ha : Function.Surjective a) (y : A →ₐ[ℝ] DualNumber B)
    (hy : ∀ x, (y x).fst = algebraMap ℝ B (e x)) :
    ∃ z : A →ₐ[ℝ] DualNumber D,
      (∀ x, (z x).fst = algebraMap ℝ D (e x)) ∧ (∀ x, a (z x).snd = (y x).snd) := by
  obtain ⟨s, hs⟩ := a.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ha)
  have hsmul (r : ℝ) (x : B) : s (algebraMap ℝ B r * x) = algebraMap ℝ D r * s x := by
    simp only [← Algebra.smul_def, map_smul]
  let z : A →ₐ[ℝ] DualNumber D := {
    toFun := fun x ↦ ⟨algebraMap ℝ D (e x), s (y x).snd⟩
    map_one' := by
      apply TrivSqZeroExt.ext <;> simp
    map_zero' := by
      apply TrivSqZeroExt.ext <;> simp
    map_add' := by
      intro x x'
      apply TrivSqZeroExt.ext
      · change algebraMap ℝ D (e (x + x')) =
          algebraMap ℝ D (e x) + algebraMap ℝ D (e x')
        simp
      · change s (y (x + x')).snd = s (y x).snd + s (y x').snd
        rw [map_add, TrivSqZeroExt.snd_add, map_add]
    map_mul' := by
      intro x x'
      apply TrivSqZeroExt.ext
      · change algebraMap ℝ D (e (x * x')) =
          algebraMap ℝ D (e x) * algebraMap ℝ D (e x')
        simp
      · change s (y (x * x')).snd =
          algebraMap ℝ D (e x) * s (y x').snd + s (y x).snd * algebraMap ℝ D (e x')
        rw [map_mul, DualNumber.snd_mul, hy, hy, map_add, hsmul,
          mul_comm (y x).snd, hsmul, mul_comm (algebraMap ℝ D (e x'))]
    commutes' := by
      intro r
      apply TrivSqZeroExt.ext
      · change algebraMap ℝ D (e (algebraMap ℝ A r)) = algebraMap ℝ D r
        rw [e.commutes, Algebra.algebraMap_self_apply]
      · change s (y (algebraMap ℝ A r)).snd = 0
        rw [y.commutes]
        exact map_zero s
  }
  refine ⟨z, fun x ↦ rfl, fun x ↦ ?_⟩
  exact LinearMap.congr_fun hs (y x).snd

set_option backward.isDefEq.respectTransparency false in
private theorem exists_tangentPoint_lift_of_surjective {K : Grp (Over S)} [IsAffine K.X.left]
    {B D : Type} [CommRing B] [CommRing D] [Algebra ℝ B] [Algebra ℝ D]
    (a : D →ₐ[ℝ] B) (ha : Function.Surjective a)
    (y : specOver ℝ (DualNumber B) ⟶ K.X)
    (hy : specOverHom ℝ (TrivSqZeroExt.fstHom ℝ B B) ≫ y = 1) :
    ∃ z : specOver ℝ (DualNumber D) ⟶ K.X,
      specOverHom ℝ (TrivSqZeroExt.fstHom ℝ D D) ≫ z = 1 ∧
      specOverHom ℝ (dualNumberBaseChange a 1) ≫ z = y := by
  let A := Γ(K.X.left, ⊤)
  let : Algebra ℝ A := AlgHomPointsPresheaf.gammaAlgebra (.of ℝ) (K.X.left.asOver S)
  let e : A →ₐ[ℝ] ℝ := pointAlgHom K.X.left 1
  have hunit (E : Type) [CommRing E] [Algebra ℝ E] :
      pointAlgHom K.X.left (1 : points ℝ K.X.left E) = (Algebra.ofId ℝ E).comp e := by
    rw [← pointAlgHom_points_map]
    congr 1
    exact (MonObj.comp_one (specOverHom ℝ (Algebra.ofId ℝ E))).symm
  let yA := pointAlgHom K.X.left y
  have hyA (b : A) : (yA b).fst = algebraMap ℝ B (e b) := by
    have h := pointAlgHom_points_map K.X.left (TrivSqZeroExt.fstHom ℝ B B) y
    change pointAlgHom K.X.left (specOverHom ℝ (TrivSqZeroExt.fstHom ℝ B B) ≫ y) = _ at h
    rw [hy, hunit B] at h
    exact (AlgHom.congr_fun h b).symm
  obtain ⟨zA, hz0, hz1⟩ := exists_lift_augmented_dualNumber e a ha yA hyA
  let E := pointAlgHomEquiv (R := DualNumber D) K.X.left
  let z := E.symm zA
  have hz : pointAlgHom K.X.left z = zA := E.apply_symm_apply _
  refine ⟨z, ?_, ?_⟩
  · apply (pointAlgHomEquiv (R := D) K.X.left).injective
    change pointAlgHom K.X.left (points.map ℝ K.X.left (TrivSqZeroExt.fstHom ℝ D D) z) =
      pointAlgHom K.X.left (1 : points ℝ K.X.left D)
    rw [pointAlgHom_points_map, hz, hunit D]
    exact AlgHom.ext hz0
  · apply (pointAlgHomEquiv (R := DualNumber B) K.X.left).injective
    change pointAlgHom K.X.left (points.map ℝ K.X.left (dualNumberBaseChange a 1) z) = _
    rw [pointAlgHom_points_map, hz]
    apply AlgHom.ext
    intro b
    change dualNumberBaseChange a 1 (zA b) = yA b
    rw [dualNumberBaseChange_apply]
    apply TrivSqZeroExt.ext
    · change a (zA b).fst = (yA b).fst
      rw [hz0, hyA, a.commutes]
    · change 1 * a (zA b).snd = (yA b).snd
      rw [one_mul, hz1]

set_option backward.isDefEq.respectTransparency false in
private theorem points_surjective_of_powerTangent {K : Grp (Over S)} [IsAffine K.X.left]
    (hcurve : ∀ (B : Type) [CommRing B] [Algebra ℝ B] (x : specOver ℝ B ⟶ K.X),
      ∃ v : specOver ℝ (Polynomial B) ⟶ K.X,
        ∀ q : ℕ, specOverHom ℝ (powerEvaluation (q : B)) ≫ v = x ^ q)
    (htangent : ∀ (B : Type) [CommRing B] [Algebra ℝ B] (y : specOver ℝ (DualNumber B) ⟶ K.X),
      specOverHom ℝ (TrivSqZeroExt.fstHom ℝ B B) ≫ y = 1 →
      ∃! x : specOver ℝ B ⟶ K.X, ∃ v : specOver ℝ (Polynomial B) ⟶ K.X,
        (∀ q : ℕ, specOverHom ℝ (powerEvaluation (q : B)) ≫ v = x ^ q) ∧
        specOverHom ℝ (powerTangentEvaluation B) ≫ v = y)
    {B D : Type} [CommRing B] [CommRing D] [Algebra ℝ B] [Algebra ℝ D]
    (a : D →ₐ[ℝ] B) (ha : Function.Surjective a) :
    Function.Surjective (fun x : specOver ℝ D ⟶ K.X ↦ specOverHom ℝ a ≫ x) := by
  intro x
  obtain ⟨v, hv⟩ := hcurve B x
  let y := specOverHom ℝ (powerTangentEvaluation B) ≫ v
  have hy : specOverHom ℝ (TrivSqZeroExt.fstHom ℝ B B) ≫ y = 1 := by
    have he : (TrivSqZeroExt.fstHom ℝ B B).comp (powerTangentEvaluation B) =
        powerEvaluation (0 : B) := by
      apply Polynomial.algHom_ext'
      · apply AlgHom.ext
        intro b
        change (powerTangentEvaluation B (Polynomial.C b)).fst =
          powerEvaluation (0 : B) (Polynomial.C b)
        simp [powerTangentEvaluation, powerEvaluation, TrivSqZeroExt.algebraMap_eq_inl]
      · change (powerTangentEvaluation B Polynomial.X).fst = powerEvaluation (0 : B) Polynomial.X
        simp [powerTangentEvaluation, powerEvaluation]
    change specOverHom ℝ (TrivSqZeroExt.fstHom ℝ B B) ≫
      specOverHom ℝ (powerTangentEvaluation B) ≫ v = 1
    rw [specOverHom_comp_assoc, he]
    simpa only [Nat.cast_zero, pow_zero] using hv 0
  obtain ⟨z, hz, hza⟩ := exists_tangentPoint_lift_of_surjective a ha y hy
  obtain ⟨w, ⟨u, hu, huz⟩, _⟩ := htangent D z hz
  obtain ⟨_, _, huniq⟩ := htangent B y hy
  obtain ⟨hwu, hwt⟩ := polynomialPowerCurve_tangent_baseChange a w u hu
  rw [huz, hza] at hwt
  exact ⟨w, (huniq _ ⟨_, hwu, hwt⟩).trans (huniq _ ⟨v, hv, rfl⟩).symm⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The actual specialization kernel is smooth over the real field. Its
points lift along every surjection of commutative real algebras.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem specializationKernel_smooth {G : Grp (Over S)} {n : ℕ}
    (f : G ⟶ GeneralLinear.groupScheme ℝ n) (m : Fin n → ℤ) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsClosedImmersion f.hom.hom.left] (P : Subobject G)
    (hP : IsClosedSubgroupScheme G P)
    (hpoints : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f m B)
    (r : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))
    (hr : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
        (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i k : Fin n),
        (generalLinearPointHom G.X.left n B f (x ≫ (r ≫ P.arrow).hom.hom)) i k =
          if m i = m k then (generalLinearPointHom G.X.left n B f (x ≫ P.arrow.hom.hom)) i k else 0) :
    let K := (P : Grp (Over S))
    let U := (equalizerSubobject r (0 : K ⟶ K) : Grp (Over S))
    Smooth U.X.hom := by
  let K := (P : Grp (Over S))
  let U := equalizerSubobject r (0 : K ⟶ K)
  let Q := (U : Grp (Over S))
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsClosedImmersion U.arrow.hom.hom.left :=
    (cocharacterFiltrationScheme_specializationKernel f m P hP hpoints r hr).1
  let : IsAffine Q.X.left := isAffine_of_isAffineHom (U.arrow.hom.hom.left ≫ P.arrow.hom.hom.left)
  let : LocallyOfFiniteType K.X.hom := by
    rw [← Over.w P.arrow.hom.hom]
    infer_instance
  let : LocallyOfFiniteType Q.X.hom := by
    rw [← Over.w U.arrow.hom.hom]
    infer_instance
  let A := Γ(Q.X.left, ⊤)
  let : Algebra ℝ A := gammaAlgebra RR Q.X
  have hcurve (B : Type) [CommRing B] [Algebra ℝ B] (x : specOver ℝ B ⟶ Q.X) :
      ∃ v : specOver ℝ (Polynomial B) ⟶ Q.X,
        ∀ q : ℕ, specOverHom ℝ (powerEvaluation (q : B)) ≫ v = x ^ q := by
    obtain ⟨v, hv, _⟩ := exists_specializationKernel_polynomialPowers f m P hP hpoints r hr B x
    exact ⟨v, hv.1⟩
  have hformal : Algebra.FormallySmooth ℝ A := by
    apply Algebra.FormallySmooth.iff_comp_surjective.mpr
    intro D _ _ I _ g
    let a := Ideal.Quotient.mkₐ ℝ I
    let E := pointAlgHomEquiv (R := D ⧸ I) Q.X.left
    let x := E.symm g
    have hx : pointAlgHom Q.X.left x = g := E.apply_symm_apply _
    obtain ⟨w, hw⟩ := points_surjective_of_powerTangent hcurve
      (existsUnique_specializationKernel_point_of_tangent f m P hP hpoints r hr)
      a Ideal.Quotient.mk_surjective x
    change specOverHom ℝ a ≫ w = x at hw
    refine ⟨pointAlgHom Q.X.left w, ?_⟩
    have he := pointAlgHom_points_map Q.X.left a w
    exact he.symm.trans ((congrArg (fun v : specOver ℝ (D ⧸ I) ⟶ Q.X ↦
      pointAlgHom Q.X.left v) hw).trans hx)
  let e := (Scheme.ΓSpecIso RR).commRingCatIsoToRingEquiv
  have htop := (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp
    (show LocallyOfFiniteType Q.X.hom from inferInstance)
  have hft : Algebra.FiniteType ℝ A :=
    RingHom.finiteType_algebraMap.mp
      (htop.comp (RingHom.FiniteType.of_surjective e.symm.toRingHom e.symm.surjective))
  have hs : (algebraMap ℝ A).Smooth := RingHom.smooth_algebraMap.mpr
    ⟨hformal, Algebra.FinitePresentation.of_finiteType.mp hft⟩
  change (Q.X.hom.appTop.hom.comp e.symm.toRingHom).Smooth at hs
  change Smooth Q.X.hom
  apply (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).mpr
  have hc := (RingHom.Smooth.of_bijective e.bijective).comp hs
  convert hc using 1
  ext b
  change Q.X.hom.appTop.hom b = Q.X.hom.appTop.hom (e.symm (e b))
  rw [e.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The specialization kernel is a smooth geometrically connected closed
normal unipotent subgroup of the cocharacter filtration group.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem specializationKernel_isSmoothConnectedNormalUnipotentSubgroup
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsClosedImmersion f.hom.hom.left]
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hpoints : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f m B)
    (c : 𝔾ₘ RR ⟶ G)
    (hc : ∀ u : ℝˣ, (generalLinearRealPointHom G.X.left n f (cocharacterRealMap c u) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ)))
    (r : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))
    (hr : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
        (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i k : Fin n),
        (generalLinearPointHom G.X.left n B f (x ≫ (r ≫ P.arrow).hom.hom)) i k =
          if m i = m k then (generalLinearPointHom G.X.left n B f (x ≫ P.arrow.hom.hom)) i k else 0) :
    let K := (P : Grp (Over S))
    let U := equalizerSubobject r (0 : K ⟶ K)
    Langlands.ReductiveGroups.IsSmoothConnectedUnipotentSubgroup ℝ K U ∧
      IsNormalSubgroupScheme K U := by
  let K := (P : Grp (Over S))
  let U := equalizerSubobject r (0 : K ⟶ K)
  let Q := (U : Grp (Over S))
  obtain ⟨hclosed, hnormal, _⟩ := cocharacterFiltrationScheme_specializationKernel f m P hP hpoints r hr
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsClosedImmersion U.arrow.hom.hom.left := hclosed
  let : IsAffine Q.X.left := isAffine_of_isAffineHom (U.arrow.hom.hom.left ≫ P.arrow.hom.hom.left)
  let : LocallyOfFiniteType K.X.hom := by
    rw [← Over.w P.arrow.hom.hom]
    infer_instance
  let : LocallyOfFiniteType Q.X.hom := by
    rw [← Over.w U.arrow.hom.hom]
    infer_instance
  let hSub : Langlands.ReductiveGroups.IsSmoothConnectedAlgebraicSubgroup K U :=
    ⟨hclosed, specializationKernel_smooth f m P hP hpoints r hr,
      isAffineHom_of_isAffine _, inferInstance,
      specializationKernel_geometricallyConnected f m P hP hpoints c hc r hr⟩
  refine ⟨⟨hSub, ?_⟩, hnormal⟩
  let := hSub.2.toIsAlgebraicGroup
  apply Langlands.ReductiveGroups.isUnipotentAlgebraicGroup_of_hopfSpec_fixedVectors
  intro H e V ρ hV
  let : Nontrivial V := hV
  obtain ⟨_, _, _, _, _, _, _, _, _, hH, _⟩ :=
    exists_specializationKernel_coordinateAction f m P hP hpoints c hc r hr
  exact (hH H e).2 V ρ


end Langlands.RealCoveringGroups
