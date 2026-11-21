import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedTorus

/-!
# Complexification of the original matrix representation

The original real general linear group, after scheme base change, is
identified with the complex general linear group by the natural
identification of their matrices on each test scheme.

## Knowledge base

The home entry is `unitary_shimura.algebraic_cartan_lie_comparison`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj MonoidalCategory
open AlgebraicGeometry.Scheme TauCeti Opposite
open Langlands.AlgebraicGeometry

noncomputable section

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- The pullback adjunction preserves pointwise multiplication on the points
of a group object. -/
def pullbackPointMulEquiv {S T : Scheme} (f : T ⟶ S)
    (G : Grp (Over S)) (X : Over T) :
    (X ⟶ ((Over.pullback f).mapGrp.obj G).X) ≃* ((Over.map f).obj X ⟶ G.X) where
  toEquiv := ((Over.mapPullbackAdj f).homEquiv X G.X).symm
  map_mul' p q := by
    let F := Over.pullback f
    let a := Over.mapPullbackAdj f
    let p' : X ⟶ F.obj G.X := p
    let q' : X ⟶ F.obj G.X := q
    change (a.homEquiv X G.X).symm
      (lift p' q' ≫ (Functor.LaxMonoidal.μ F G.X G.X ≫ F.map μ[G.X])) =
      lift ((a.homEquiv X G.X).symm p') ((a.homEquiv X G.X).symm q') ≫ μ[G.X]
    rw [← Category.assoc, a.homEquiv_naturality_right_symm]
    apply congrArg (fun r ↦ r ≫ μ[G.X])
    apply CartesianMonoidalCategory.hom_ext
    · rw [← a.homEquiv_naturality_right_symm, Category.assoc, Functor.Monoidal.μ_fst,
        lift_fst, lift_fst]
    · rw [← a.homEquiv_naturality_right_symm, Category.assoc, Functor.Monoidal.μ_snd,
        lift_snd, lift_snd]

/-- The point corresponding by adjunction is the original point composed
with the projection of the pullback. -/
theorem pullbackPointMulEquiv_left {S T : Scheme} (f : T ⟶ S)
    (G : Grp (Over S)) (X : Over T)
    (p : X ⟶ ((Over.pullback f).mapGrp.obj G).X) :
    (pullbackPointMulEquiv f G X p).left = p.left ≫ pullback.fst G.X.hom f := rfl

private def matrixOfSchemePoint (k : Type) [Field k] (n : ℕ)
    (T : Over (Spec (CommRingCat.of k))) :
    (T ⟶ (GeneralLinear.groupScheme k n).X) ≃*
      Matrix.GeneralLinearGroup (Fin n) Γ(T.left, ⊤) :=
  (CommHopfAlgCat.schemePointsAlgΓMulEquiv (GeneralLinear.coordinateHopfAlgebra k n) T).trans
    (GeneralLinear.pointsMulEquiv (R := k) n)

private theorem matrixOfSchemePoint_apply (k : Type) [Field k] (n : ℕ)
    (T : Over (Spec (CommRingCat.of k)))
    (p : T ⟶ (GeneralLinear.groupScheme k n).X) (i j : Fin n) :
    matrixOfSchemePoint k n T p i j =
      p.left.appTop ((ΓSpecIso (CommRingCat.of (GeneralLinear.coordinateHopfAlgebra k n))).inv
        (GeneralLinear.coordinateHopfAlgebraAlgEquiv k n
          (GeneralLinear.coordinateRingMap k n (MvPolynomial.X (i, j))))) := by
  let H := GeneralLinear.coordinateHopfAlgebra k n
  let p' : T ⟶ (Spec (.of H)).asOver (Spec (.of k)) := p
  change (GeneralLinear.pointsMulEquiv (R := k) n
    (CommHopfAlgCat.schemePointsAlgΓMulEquiv H T p')) i j = _
  rw [GeneralLinear.pointsMulEquiv_apply, GeneralLinear.pointToGeneralLinear_apply,
    CommHopfAlgCat.schemePointsAlgΓMulEquiv_apply]
  rfl

private theorem matrixOfSchemePoint_precomp (k : Type) [Field k] (n : ℕ)
    {S T : Over (Spec (CommRingCat.of k))} (f : S ⟶ T)
    (p : T ⟶ (GeneralLinear.groupScheme k n).X) :
    matrixOfSchemePoint k n S (f ≫ p) =
      Matrix.GeneralLinearGroup.map f.left.appTop.hom (matrixOfSchemePoint k n T p) := by
  apply Units.ext
  ext i j
  change matrixOfSchemePoint k n S (f ≫ p) i j =
    f.left.appTop (matrixOfSchemePoint k n T p i j)
  rw [matrixOfSchemePoint_apply, matrixOfSchemePoint_apply, Over.comp_left,
    Scheme.Hom.comp_appTop]
  rfl

local notation "RR" => CommRingCat.of ℝ
local notation "CC" => CommRingCat.of ℂ
local notation "bRC" => Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))

local notation "Fℂ" => Over.pullback bRC
local notation "Sℂ" => 𝟙_ (Over (Spec CC))
local notation "Sℝℂ" => specOver ℝ ℂ

private def complexPointSourceIso : (Over.map bRC).obj Sℂ ≅ Sℝℂ :=
  Over.isoMk (Iso.refl (Spec CC)) (by
    change 𝟙 (Spec CC) ≫ bRC = 𝟙 (Spec CC) ≫ bRC
    rfl)

/-- Complex points of the original real scheme are the rational points of its
scalar extension. The correspondence is induced by the pullback adjunction.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
def complexPointEquiv (X : Over (Spec RR)) :
    (Sℝℂ ⟶ X) ≃ (Sℂ ⟶ (Fℂ).obj X) :=
  (complexPointSourceIso.symm.homCongr (Iso.refl X)).trans
    ((Over.mapPullbackAdj bRC).homEquiv Sℂ X)

set_option backward.isDefEq.respectTransparency false in
/-- The correspondence of points of a complexification respects evaluation
of a morphism.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem complexPointEquiv_natural {X Y : Over (Spec RR)} (f : X ⟶ Y) (p : Sℝℂ ⟶ X) :
    complexPointEquiv X p ≫ (Fℂ).map f = complexPointEquiv Y (p ≫ f) := by
  let a := Over.mapPullbackAdj bRC
  change a.homEquiv Sℂ X (complexPointSourceIso.hom ≫ p ≫ 𝟙 X) ≫ (Fℂ).map f =
    a.homEquiv Sℂ Y (complexPointSourceIso.hom ≫ (p ≫ f) ≫ 𝟙 Y)
  simp only [Category.comp_id, ← Category.assoc]
  exact (a.homEquiv_naturality_right _ _).symm

/-- The correspondence of complex points of a group scheme and its scalar
extension is multiplicative.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
def complexPointMulEquiv (G : Grp (Over (Spec RR))) :
    (Sℝℂ ⟶ G.X) ≃* (Sℂ ⟶ ((Fℂ).mapGrp.obj G).X) :=
  ((yonedaGrpObj G.X).mapIso complexPointSourceIso.op).groupIsoToMulEquiv.trans
    (pullbackPointMulEquiv bRC G Sℂ).symm

@[simp]
theorem complexPointMulEquiv_apply (G : Grp (Over (Spec RR))) (p : Sℝℂ ⟶ G.X) :
    complexPointMulEquiv G p = complexPointEquiv G.X p := by
  change (Over.mapPullbackAdj bRC).homEquiv Sℂ G.X (complexPointSourceIso.hom ≫ p) =
    (Over.mapPullbackAdj bRC).homEquiv Sℂ G.X (complexPointSourceIso.hom ≫ p ≫ 𝟙 G.X)
  rw [Category.comp_id]

/-- Extension of real points to the actual complexification. -/
def realPointComplexificationHom (G : Grp (Over (Spec RR))) :
    (specOver ℝ ℝ ⟶ G.X) →* (Sℂ ⟶ ((Fℂ).mapGrp.obj G).X) :=
  (complexPointMulEquiv G).toMonoidHom.comp
    { toFun := fun p ↦ specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ p
      map_one' := MonObj.comp_one _
      map_mul' := fun _ _ ↦ MonObj.comp_mul _ _ _ }

set_option backward.isDefEq.respectTransparency false in
theorem complexPointMulEquiv_left_eq_pointOfComplexification (G : Grp (Over (Spec RR)))
    (p : specOver ℝ ℂ ⟶ G.X) :
    (complexPointMulEquiv G p).left = (pointOfComplexification G.X p).left := by
  rw [complexPointMulEquiv_apply]
  apply pullback.hom_ext
  · simp [complexPointEquiv, Over.mapPullbackAdj, pointOfComplexification]
    change 𝟙 (Spec CC) ≫ p.left = p.left
    exact Category.id_comp p.left
  · simp [complexPointEquiv, Over.mapPullbackAdj, pointOfComplexification]

set_option backward.isDefEq.respectTransparency false in
theorem realPointComplexificationHom_injective (G : Grp (Over (Spec RR))) [IsAffine G.X.left] :
    Function.Injective (realPointComplexificationHom G) := by
  intro p q h
  have hpq : specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ p =
      specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ q := (complexPointMulEquiv G).injective h
  apply Over.OverMorphism.ext
  apply (cancel_mono G.X.left.isoSpec.hom).mp
  let p' : Spec RR ⟶ G.X.left := p.left
  let q' : Spec RR ⟶ G.X.left := q.left
  let ep : Γ(G.X.left, ⊤) ⟶ RR := p'.appTop ≫ (ΓSpecIso RR).hom
  let eq : Γ(G.X.left, ⊤) ⟶ RR := q'.appTop ≫ (ΓSpecIso RR).hom
  have hp : p' ≫ G.X.left.isoSpec.hom = Spec.map ep := by
    rw [← Scheme.isoSpec_hom_naturality p', Scheme.isoSpec_Spec_hom, Spec.map_comp]
  have hq : q' ≫ G.X.left.isoSpec.hom = Spec.map eq := by
    rw [← Scheme.isoSpec_hom_naturality q', Scheme.isoSpec_Spec_hom, Spec.map_comp]
  have hh := congrArg (fun r : specOver ℝ ℂ ⟶ G.X ↦ r.left ≫ G.X.left.isoSpec.hom) hpq
  change (bRC ≫ p') ≫ G.X.left.isoSpec.hom =
    (bRC ≫ q') ≫ G.X.left.isoSpec.hom at hh
  simp only [Category.assoc, hp, hq, ← Spec.map_comp] at hh
  have hr := Spec.map_injective hh
  have he : ep = eq := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Complex.ofReal_injective
    exact congrArg (fun f : Γ(G.X.left, ⊤) ⟶ CC ↦ f a) hr
  exact hp.trans ((congrArg Spec.map he).trans hq.symm)

set_option backward.isDefEq.respectTransparency false in
private def generalLinearComplexificationYoneda (n : ℕ) :
    yonedaGrp.obj ((Over.pullback bRC).mapGrp.obj (GeneralLinear.groupScheme ℝ n)) ≅
      yonedaGrp.obj (GeneralLinear.groupScheme ℂ n) := by
  let G := GeneralLinear.groupScheme ℝ n
  let F := Over.pullback bRC
  let M := Over.map bRC
  let a := Over.mapPullbackAdj bRC
  let E (T : Over (Spec CC)) :
      (T ⟶ (F.mapGrp.obj G).X) ≃* (T ⟶ (GeneralLinear.groupScheme ℂ n).X) :=
    (pullbackPointMulEquiv bRC G T).trans
      ((matrixOfSchemePoint ℝ n (M.obj T)).trans (matrixOfSchemePoint ℂ n T).symm)
  exact NatIso.ofComponents (fun T ↦ MulEquiv.toGrpIso (E T.unop)) (by
      intro T U f
      apply GrpCat.hom_ext
      apply MonoidHom.ext
      intro p
      change E U.unop (f.unop ≫ p) = f.unop ≫ E T.unop p
      apply (matrixOfSchemePoint ℂ n U.unop).injective
      change (matrixOfSchemePoint ℂ n U.unop)
          ((matrixOfSchemePoint ℂ n U.unop).symm
            (matrixOfSchemePoint ℝ n (M.obj U.unop)
              ((a.homEquiv U.unop G.X).symm (f.unop ≫ p)))) =
        (matrixOfSchemePoint ℂ n U.unop)
          (f.unop ≫ (matrixOfSchemePoint ℂ n T.unop).symm
            (matrixOfSchemePoint ℝ n (M.obj T.unop) ((a.homEquiv T.unop G.X).symm p)))
      rw [MulEquiv.apply_symm_apply, matrixOfSchemePoint_precomp ℂ,
        MulEquiv.apply_symm_apply, a.homEquiv_naturality_left_symm,
        matrixOfSchemePoint_precomp ℝ]
      rfl)

def generalLinearComplexification (n : ℕ) :
    ((Over.pullback bRC).mapGrp.obj (GeneralLinear.groupScheme ℝ n)) ≅
      GeneralLinear.groupScheme ℂ n :=
  yonedaGrpFullyFaithful.preimageIso (generalLinearComplexificationYoneda n)

set_option backward.isDefEq.respectTransparency false in
private theorem matrixOfSchemePoint_complexification (n : ℕ) (T : Over (Spec CC))
    (q : T ⟶ ((Over.pullback bRC).mapGrp.obj (GeneralLinear.groupScheme ℝ n)).X) :
    matrixOfSchemePoint ℂ n T (q ≫ (generalLinearComplexification n).hom.hom.hom) =
      matrixOfSchemePoint ℝ n ((Over.map bRC).obj T)
        (pullbackPointMulEquiv bRC (GeneralLinear.groupScheme ℝ n) T q) := by
  have h := congrArg (fun t : yonedaGrp.obj
        ((Over.pullback bRC).mapGrp.obj (GeneralLinear.groupScheme ℝ n)) ⟶
        yonedaGrp.obj (GeneralLinear.groupScheme ℂ n) ↦ (t.app (op T)) q)
    (yonedaGrpFullyFaithful.map_preimage (generalLinearComplexificationYoneda n).hom)
  change q ≫ (generalLinearComplexification n).hom.hom.hom =
    (matrixOfSchemePoint ℂ n T).symm (matrixOfSchemePoint ℝ n ((Over.map bRC).obj T)
      (pullbackPointMulEquiv bRC (GeneralLinear.groupScheme ℝ n) T q)) at h
  rw [h, MulEquiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem matrixOfSchemePoint_spec (k A : Type) [Field k] [CommRing A] [Algebra k A]
    (n : ℕ) (p : specOver k A ⟶ (GeneralLinear.groupScheme k n).X) :
    Matrix.GeneralLinearGroup.map (ΓSpecIso (.of A)).hom.hom
      (matrixOfSchemePoint k n (specOver k A) p) = GeneralLinear.schemePointsMulEquiv n A p := by
  let e := GeneralLinear.groupSchemePointMulEquiv (R := k) n A
  obtain ⟨q, rfl⟩ := e.surjective p
  rw [GeneralLinear.schemePointsMulEquiv_groupSchemePointMulEquiv]
  apply Units.ext
  ext i j
  change (ΓSpecIso (.of A)).hom (matrixOfSchemePoint k n (specOver k A) (e q) i j) = _
  rw [matrixOfSchemePoint_apply, GeneralLinear.pointsMulEquiv_apply,
    GeneralLinear.pointToGeneralLinear_apply]
  let a := GeneralLinear.coordinateHopfAlgebraAlgEquiv k n
    (GeneralLinear.coordinateRingMap k n (MvPolynomial.X (i, j)))
  change (ΓSpecIso (.of A)).hom ((e q).left.appTop
    ((ΓSpecIso (.of (GeneralLinear.coordinateHopfAlgebra k n))).inv a)) = q.ofConv a
  rw [GeneralLinear.groupSchemePointMulEquiv_apply_left]
  simp only [eqToHom_refl, Category.comp_id]
  change (((Spec.map (CommRingCat.ofHom q.ofConv)).appTop ≫ (ΓSpecIso (.of A)).hom)
    ((ΓSpecIso (.of (GeneralLinear.coordinateHopfAlgebra k n))).inv a)) = q.ofConv a
  rw [Scheme.ΓSpecIso_naturality]
  simp

set_option backward.isDefEq.respectTransparency false in
theorem schemePointsMulEquiv_complexification (n : ℕ)
    (p : specOver ℝ ℂ ⟶ (GeneralLinear.groupScheme ℝ n).X) :
    GeneralLinear.schemePointsMulEquiv n ℂ
      (pointOfComplexification _ p ≫ (generalLinearComplexification n).hom.hom.hom) =
        GeneralLinear.schemePointsMulEquiv n ℂ p := by
  let G := GeneralLinear.groupScheme ℝ n
  let T := specOver ℂ ℂ
  let q := pointOfComplexification G.X p
  let r := pullbackPointMulEquiv bRC G T q
  have hleft : r.left = p.left := by
    change q.left ≫ pullback.fst G.X.hom bRC = p.left
    exact pointOfComplexification_fst _ p
  have hmat : matrixOfSchemePoint ℝ n ((Over.map bRC).obj T) r =
      matrixOfSchemePoint ℝ n (specOver ℝ ℂ) p := by
    apply Units.ext
    ext i j
    change matrixOfSchemePoint ℝ n ((Over.map bRC).obj T) r i j =
      matrixOfSchemePoint ℝ n (specOver ℝ ℂ) p i j
    rw [matrixOfSchemePoint_apply, matrixOfSchemePoint_apply]
    exact congrArg (fun m : Spec CC ⟶ G.X.left ↦ m.appTop
      ((ΓSpecIso (.of (GeneralLinear.coordinateHopfAlgebra ℝ n))).inv
        (GeneralLinear.coordinateHopfAlgebraAlgEquiv ℝ n
          (GeneralLinear.coordinateRingMap ℝ n (MvPolynomial.X (i, j)))))) hleft
  rw [← matrixOfSchemePoint_spec ℂ, ← matrixOfSchemePoint_spec ℝ,
    matrixOfSchemePoint_complexification]
  exact congrArg (Matrix.GeneralLinearGroup.map (ΓSpecIso CC).hom.hom) hmat

/-- Scalar extension of the original algebraic representation, with the
complex general linear group as its target. -/
def complexifiedMatrixRepresentation {G : Grp (Over (Spec RR))} {n : ℕ}
    (f : G ⟶ GeneralLinear.groupScheme ℝ n) :
    ((Over.pullback bRC).mapGrp.obj G) ⟶ GeneralLinear.groupScheme ℂ n :=
  (Over.pullback bRC).mapGrp.map f ≫ (generalLinearComplexification n).hom

set_option backward.isDefEq.respectTransparency false in
/-- The complexification of the original faithful matrix realization is
a closed immersion.

Blueprint: unitary_shimura.algebraic_cartan_lie_comparison
-/
theorem isClosedImmersion_complexifiedMatrixRepresentation
    {G : Grp (Over (Spec RR))} {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n)
    [IsClosedImmersion f.hom.hom.left] :
    IsClosedImmersion (complexifiedMatrixRepresentation f).hom.hom.left := by
  let H := GeneralLinear.groupScheme ℝ n
  let φ := ((Over.pullback bRC).map f.hom.hom).left
  have hs : φ ≫ pullback.snd H.X.hom bRC = pullback.snd G.X.hom bRC := by
    simp [φ, H, Over.pullback_map_left]
  have hf : φ ≫ pullback.fst H.X.hom bRC = pullback.fst G.X.hom bRC ≫ f.hom.hom.left := by
    simp [φ, H, Over.pullback_map_left]
  have h := IsPullback.of_right (h₁₁ := φ) (h₂₁ := f.hom.hom.left) (by
    rw [hs, Over.w f.hom.hom]
    exact (IsPullback.of_hasPullback G.X.hom bRC).flip) hf
      (IsPullback.of_hasPullback H.X.hom bRC).flip
  let : IsClosedImmersion φ := MorphismProperty.of_isPullback
    (P := @IsClosedImmersion) h.flip ‹IsClosedImmersion f.hom.hom.left›
  let e := (generalLinearComplexification n).hom
  let : IsIso e.hom.hom.left := inferInstanceAs
    (IsIso (((Grp.forget (Over (Spec CC))) ⋙ Over.forget (Spec CC)).map e))
  change IsClosedImmersion (φ ≫ e.hom.hom.left)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The complexified representation evaluates a real point by extending
the entries of its original matrix from the real to the complex field.

Blueprint: unitary_shimura.algebraic_cartan_lie_comparison
-/
theorem complexifiedMatrixRepresentation_apply_realPoint
    {G : Grp (Over (Spec RR))} {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n)
    (p : specOver ℝ ℝ ⟶ G.X) :
    GeneralLinear.schemePointsMulEquiv n ℂ
      (pointOfComplexification G.X (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ p) ≫
        (complexifiedMatrixRepresentation f).hom.hom) =
      Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ)
        (GeneralLinear.schemePointsMulEquiv n ℝ (p ≫ f.hom.hom)) := by
  rw [complexifiedMatrixRepresentation, Grp.comp_hom_hom, ← Category.assoc]
  change GeneralLinear.schemePointsMulEquiv n ℂ
      ((pointOfComplexification G.X (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ p) ≫
        (Over.pullback bRC).map f.hom.hom) ≫ (generalLinearComplexification n).hom.hom.hom) = _
  rw [pointOfComplexification_natural, schemePointsMulEquiv_complexification, Category.assoc]
  exact GeneralLinear.schemePointsMulEquiv_mapValue n ℝ (Algebra.ofId ℝ ℂ) (p ≫ f.hom.hom)

local notation "SC" => specOver ℂ ℂ
local notation "GL" => GeneralLinear.groupScheme ℂ

private def complexStructurePoint (T : Over (Spec CC)) : T ⟶ SC :=
  Over.homMk T.hom (by
    change T.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) = _
    simp)

@[simp]
private theorem comp_complexStructurePoint {T U : Over (Spec CC)} (f : T ⟶ U) :
    f ≫ complexStructurePoint U = complexStructurePoint T :=
  Over.OverMorphism.ext (Over.w f)

private theorem complexStructurePoint_self : complexStructurePoint SC = 𝟙 SC := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) = _
  simp
  rfl

set_option backward.isDefEq.respectTransparency false in
private def conjugationByComplexPointYoneda (n : ℕ) (q : SC ⟶ (GL n).X) :
    yonedaGrp.obj (GL n) ≅ yonedaGrp.obj (GL n) :=
  NatIso.ofComponents
    (fun T ↦ MulEquiv.toGrpIso (MulAut.conj (complexStructurePoint T.unop ≫ q))) (by
      intro T U f
      apply GrpCat.hom_ext
      apply MonoidHom.ext
      intro p
      let m : (T.unop ⟶ (GL n).X) →* (U.unop ⟶ (GL n).X) :=
        ((yonedaGrp.obj (GL n)).map f).hom
      let p' : T.unop ⟶ (GL n).X := p
      let x := complexStructurePoint T.unop ≫ q
      let y := complexStructurePoint U.unop ≫ q
      have hm : m x = y := by
        change f.unop ≫ (complexStructurePoint T.unop ≫ q) = _
        rw [← Category.assoc, comp_complexStructurePoint]
      change y * m p' * y⁻¹ = m (x * p' * x⁻¹)
      rw [map_mul, map_mul, map_inv, hm])

def generalLinearConjugation (n : ℕ) (u : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    GL n ≅ GL n :=
  yonedaGrpFullyFaithful.preimageIso
    (conjugationByComplexPointYoneda n ((GeneralLinear.schemePointsMulEquiv n ℂ).symm u))

set_option backward.isDefEq.respectTransparency false in
theorem schemePointsMulEquiv_generalLinearConjugation
    (n : ℕ) (u : Matrix.GeneralLinearGroup (Fin n) ℂ) (p : SC ⟶ (GL n).X) :
    GeneralLinear.schemePointsMulEquiv n ℂ (p ≫ (generalLinearConjugation n u).hom.hom.hom) =
      u * GeneralLinear.schemePointsMulEquiv n ℂ p * u⁻¹ := by
  let q : SC ⟶ (GL n).X := (GeneralLinear.schemePointsMulEquiv (R := ℂ) n ℂ).symm u
  have h := congrArg (fun t : yonedaGrp.obj (GL n) ⟶ yonedaGrp.obj (GL n) ↦ (t.app (op SC)) p)
    (yonedaGrpFullyFaithful.map_preimage (conjugationByComplexPointYoneda n q).hom)
  change p ≫ (generalLinearConjugation n u).hom.hom.hom =
    (complexStructurePoint SC ≫ q) * p * (complexStructurePoint SC ≫ q)⁻¹ at h
  rw [h, complexStructurePoint_self, Category.id_comp, map_mul, map_mul, map_inv]
  rw [show GeneralLinear.schemePointsMulEquiv n ℂ q = u from MulEquiv.apply_symm_apply _ _]

set_option backward.isDefEq.respectTransparency false in
/-- The original closed matrix realization, complexified and expressed in
a specified complex basis, still embeds the actual complexified group.

Blueprint: unitary_shimura.algebraic_cartan_lie_comparison
-/
theorem exists_closedImmersion_complexifiedMatrixRepresentation_conj
    {G : Grp (Over (Spec RR))} {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n)
    [IsClosedImmersion f.hom.hom.left] (u : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    ∃ i : ((Over.pullback bRC).mapGrp.obj G) ⟶ GL n,
      IsClosedImmersion i.hom.hom.left ∧
      ∀ p : specOver ℝ ℝ ⟶ G.X,
        GeneralLinear.schemePointsMulEquiv n ℂ
          (pointOfComplexification G.X (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ p) ≫ i.hom.hom) =
          u * Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ)
            (GeneralLinear.schemePointsMulEquiv n ℝ (p ≫ f.hom.hom)) * u⁻¹ := by
  let e := (generalLinearConjugation n u).hom
  let i := complexifiedMatrixRepresentation f ≫ e
  refine ⟨i, ?_, fun p ↦ ?_⟩
  · let : IsClosedImmersion (complexifiedMatrixRepresentation f).hom.hom.left :=
      isClosedImmersion_complexifiedMatrixRepresentation f
    let : IsIso e.hom.hom.left := inferInstanceAs
      (IsIso (((Grp.forget (Over (Spec CC))) ⋙ Over.forget (Spec CC)).map e))
    change IsClosedImmersion ((complexifiedMatrixRepresentation f).hom.hom.left ≫ e.hom.hom.left)
    infer_instance
  · let x := pointOfComplexification G.X (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ p)
    have hx : x ≫ i.hom.hom =
        (x ≫ (complexifiedMatrixRepresentation f).hom.hom) ≫ e.hom.hom :=
      (Category.assoc _ _ _).symm
    calc
      _ = GeneralLinear.schemePointsMulEquiv n ℂ
          ((x ≫ (complexifiedMatrixRepresentation f).hom.hom) ≫ e.hom.hom) :=
        congrArg (GeneralLinear.schemePointsMulEquiv (R := ℂ) n ℂ) hx
      _ = u * GeneralLinear.schemePointsMulEquiv n ℂ
          (x ≫ (complexifiedMatrixRepresentation f).hom.hom) * u⁻¹ :=
        schemePointsMulEquiv_generalLinearConjugation n u _
      _ = _ := congrArg (fun a ↦ u * a * u⁻¹)
        (complexifiedMatrixRepresentation_apply_realPoint f p)

end Langlands.RealCoveringGroups
