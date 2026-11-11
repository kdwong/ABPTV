import LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationAlgebraPoints
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GradedBialgebraFixedVectors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicImaginaryCentralizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OppositeRootMatrices
import LanglandsLean.AlgebraicGroups.ReductiveGroups.UnipotentRadical
import LanglandsLean.AlgebraicGroups.Tori.GeneralLinearWeightCocharacter
import LanglandsLean.AlgebraicGeometry.AlgebraicSubgroup
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The closed subgroup scheme preserving the cocharacter weight filtration

The home entry is `unitary_shimura.cocharacter_conjugation`.
The defining equations are the forbidden entries of the universal matrix.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite TauCeti
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgHomPointsPresheaf Langlands.Tori
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR

local instance filtrationSchemeGammaAlgebra (T : Over S) : Algebra ℝ Γ(T.left, ⊤) :=
  gammaAlgebra RR T
local instance filtrationSchemeOver (G : Grp (Over S)) : G.X.left.Over S := ⟨G.X.hom⟩
local instance filtrationSchemeGrpObj (G : Grp (Over S)) : GrpObj (G.X.left.asOver S) := G.grp

set_option backward.isDefEq.respectTransparency false in
private theorem exists_closed_locus (Z : Over S) [IsAffine Z.left]
    (I : Ideal Γ(Z.left, ⊤)) :
    ∃ (Y : Over S) (i : Y ⟶ Z), IsClosedImmersion i.left ∧
      ∀ (T : Over S) (p : T ⟶ Z),
        (∃ q : T ⟶ Y, q ≫ i = p) ↔ I ≤ RingHom.ker p.left.appTop.hom := by
  let A := Γ(Z.left, ⊤)
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ Z.left.isoSpec.inv
  let Y := Over.mk (q ≫ Z.hom)
  let i : Y ⟶ Z := Over.homMk q rfl
  let : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let hqClosed : IsClosedImmersion q := IsClosedImmersion.comp _ _
  have hqcomp : q ≫ Z.left.toSpecΓ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
    change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ Z.left.isoSpec.inv) ≫
      Z.left.isoSpec.hom = _
    simp
  let e := Scheme.ΓSpecIso (.of (A ⧸ I))
  have hq : q.appTop ≫ e.hom = CommRingCat.ofHom (Ideal.Quotient.mk I) := by
    have h := congrArg (fun f ↦ f.appTop ≫ e.hom) hqcomp
    simp only [Scheme.Hom.comp_appTop, Category.assoc, e, Scheme.ΓSpecIso_naturality,
      Scheme.toSpecΓ_appTop] at h
    exact (cancel_epi (Scheme.ΓSpecIso Γ(Z.left, ⊤)).hom).mp h
  have hk : RingHom.ker q.appTop.hom = I := by
    ext a
    change q.appTop a = 0 ↔ a ∈ I
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have ha := congrArg (fun f : Γ(Z.left, ⊤) ⟶ .of (A ⧸ I) ↦ f a) hq
    change e.hom (q.appTop a) = Ideal.Quotient.mk I a at ha
    rw [← ha]
    exact (map_eq_zero_iff e.hom.hom e.commRingCatIsoToRingEquiv.injective).symm
  refine ⟨Y, i, hqClosed, ?_⟩
  intro T p
  constructor
  · rintro ⟨r, rfl⟩ a ha
    have hz : q.appTop a = 0 := by
      change a ∈ RingHom.ker q.appTop.hom
      rwa [hk]
    change (r.left ≫ q).appTop a = 0
    rw [Scheme.Hom.comp_appTop]
    change r.left.appTop (q.appTop a) = 0
    exact (congrArg (fun x ↦ r.left.appTop x) hz).trans (map_zero r.left.appTop.hom)
  · intro hp
    let : IsClosedImmersion q := hqClosed
    obtain ⟨hY, hsurj⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine q
    let := hY
    obtain ⟨r, hr⟩ := affine_factor_of_ker_le q hsurj p.left (hk.symm ▸ hp)
    let r' : T ⟶ Y := Over.homMk r (by
      change r ≫ q ≫ Z.hom = T.hom
      rw [← Category.assoc, hr, Over.w p])
    exact ⟨r', Over.OverMorphism.ext hr⟩

variable {G : Grp (Over S)} {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n)
  (m : Fin n → ℤ)

private def filtrationGammaHom (T : Over S) :
    (T ⟶ G.X) →* Matrix.GeneralLinearGroup (Fin n) Γ(T.left, ⊤) :=
  (generalLinearGammaPoints n T).toMonoidHom.comp (((yonedaGrp.map f).app (op T)).hom)

set_option backward.isDefEq.respectTransparency false in
private theorem filtrationGammaHom_precomp {T U : Over S} (g : T ⟶ U) (x : U ⟶ G.X) :
    filtrationGammaHom f T (g ≫ x) =
      Matrix.GeneralLinearGroup.map (gammaAlgHom RR g).toRingHom
        (filtrationGammaHom f U x) := by
  change generalLinearGammaPoints n T ((g ≫ x) ≫ f.hom.hom) = _
  rw [Category.assoc]
  exact generalLinearGammaPoints_precomp n g (x ≫ f.hom.hom)

private theorem filtrationGammaHom_entry_precomp {T U : Over S} (g : T ⟶ U)
    (x : U ⟶ G.X) (i j : Fin n) :
    (filtrationGammaHom f T (g ≫ x)) i j =
      gammaAlgHom RR g ((filtrationGammaHom f U x) i j) := by
  rw [filtrationGammaHom_precomp f]
  rfl

private theorem filtrationGammaHom_injective [IsClosedImmersion f.hom.hom.left] (T : Over S) :
    Function.Injective (filtrationGammaHom f T) := by
  let : Mono f.hom.hom := Over.mono_of_mono_left f.hom.hom
  intro x y h
  apply (cancel_mono f.hom.hom).mp
  exact (generalLinearGammaPoints n T).injective h

private def filtrationGammaSubgroup (T : Over S) : Subgroup (T ⟶ G.X) :=
  (cocharacterMatrixStabilizer (B := Γ(T.left, ⊤)) m).comap (filtrationGammaHom f T)

private theorem filtrationGammaSubgroup_precomp {T U : Over S} (g : T ⟶ U)
    {x : U ⟶ G.X} (hx : x ∈ filtrationGammaSubgroup f m U) :
    g ≫ x ∈ filtrationGammaSubgroup f m T := by
  change ((filtrationGammaHom f U x : Matrix.GeneralLinearGroup (Fin n) Γ(U.left, ⊤)) :
    Matrix (Fin n) (Fin n) Γ(U.left, ⊤)).BlockTriangular (fun i ↦ -m i) at hx
  change (filtrationGammaHom f T (g ≫ x) : Matrix (Fin n) (Fin n) Γ(T.left, ⊤)).BlockTriangular
    (fun i ↦ -m i)
  rw [filtrationGammaHom_precomp f]
  exact hx.map (gammaAlgHom RR g)

private def filtrationGammaPresheaf : (Over S)ᵒᵖ ⥤ GrpCat where
  obj T := GrpCat.of (filtrationGammaSubgroup f m T.unop)
  map {T U} g := GrpCat.ofHom (by
    let q := ((yonedaGrp.obj G).map g).hom
    exact {
      toFun := fun x ↦ ⟨q x.val, filtrationGammaSubgroup_precomp f m g.unop x.property⟩
      map_one' := Subtype.ext q.map_one
      map_mul' := fun x y ↦ Subtype.ext (q.map_mul x.val y.val) })
  map_id T := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    change (𝟙 T).unop ≫ x.val = x.val
    simp
  map_comp g h := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    change (g ≫ h).unop ≫ x.val = h.unop ≫ g.unop ≫ x.val
    rw [unop_comp, Category.assoc]

private def filtrationGammaInclusion :
    filtrationGammaPresheaf f m ⟶ yonedaGrp.obj G where
  app T := GrpCat.ofHom (filtrationGammaSubgroup f m T.unop).subtype
  naturality _ _ _ := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    rfl

private def filtrationIdeal : Ideal Γ(G.X.left, ⊤) :=
  Ideal.span {a | ∃ i j, m i < m j ∧ a = (filtrationGammaHom f G.X (𝟙 G.X)) i j}

private theorem mem_filtrationGammaSubgroup_iff (T : Over S) (x : T ⟶ G.X) :
    x ∈ filtrationGammaSubgroup f m T ↔ filtrationIdeal f m ≤ RingHom.ker x.left.appTop.hom := by
  have he (i j : Fin n) : (filtrationGammaHom f T x) i j =
      x.left.appTop ((filtrationGammaHom f G.X (𝟙 G.X)) i j) := by
    have h := filtrationGammaHom_precomp f x (𝟙 G.X)
    rw [Category.comp_id] at h
    rw [h]
    rfl
  change (filtrationGammaHom f T x : Matrix (Fin n) (Fin n) Γ(T.left, ⊤)).BlockTriangular
    (fun i ↦ -m i) ↔ _
  rw [filtrationIdeal, Ideal.span_le]
  constructor
  · intro hx a ha
    obtain ⟨i, j, hij, rfl⟩ := ha
    change x.left.appTop ((filtrationGammaHom f G.X (𝟙 G.X)) i j) = 0
    rw [← he]
    exact hx (by change -m j < -m i; omega)
  · intro hx i j hij
    rw [he]
    apply hx
    exact ⟨i, j, by change -m j < -m i at hij; omega, rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem filtrationGammaSubgroup_spec (B : Type) [CommRing B] [Algebra ℝ B] :
    filtrationGammaSubgroup f m (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f m B := by
  apply Subgroup.ext
  intro x
  have h := generalLinearGammaPoints_spec n B (x ≫ f.hom.hom)
  change Matrix.GeneralLinearGroup.map (gammaSpecAlgHom B).toRingHom
    (filtrationGammaHom f (specOver ℝ B) x) = generalLinearPointHom G.X.left n B f x at h
  change (filtrationGammaHom f (specOver ℝ B) x :
      Matrix (Fin n) (Fin n) Γ((specOver ℝ B).left, ⊤)).BlockTriangular (fun i ↦ -m i) ↔
    (generalLinearPointHom G.X.left n B f x : Matrix (Fin n) (Fin n) B).BlockTriangular
      (fun i ↦ -m i)
  rw [← h]
  constructor
  · intro hx
    exact hx.map (gammaSpecAlgHom B)
  · intro hx i j hij
    have hi : Function.Injective (gammaSpecAlgHom B) :=
      (Scheme.ΓSpecIso (.of B)).commRingCatIsoToRingEquiv.injective
    apply hi
    rw [map_zero]
    exact hx hij

set_option backward.isDefEq.respectTransparency false in
/-- The weight-filtration stabilizer is represented by a closed subgroup
scheme of the original affine group, with the prescribed points over
every commutative real algebra.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_closedSubgroup_cocharacterFiltration [IsAffine G.X.left] :
    ∃ P : Subobject G, IsClosedSubgroupScheme G P ∧
      ∀ (B : Type) [CommRing B] [Algebra ℝ B],
        subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f m B := by
  obtain ⟨Y, i, hi, hloc⟩ := exists_closed_locus G.X (filtrationIdeal f m)
  let : IsClosedImmersion i.left := hi
  let : Mono i := Over.mono_of_mono_left i
  have hfac (T : Over S) (x : T ⟶ G.X) :
      (∃ y : T ⟶ Y, y ≫ i = x) ↔ x ∈ filtrationGammaSubgroup f m T :=
    (hloc T x).trans (mem_filtrationGammaSubgroup_iff f m T x).symm
  let F := filtrationGammaPresheaf f m
  let α : (F ⋙ forget GrpCat).RepresentableBy Y :=
    { homEquiv := fun {T} ↦ Equiv.ofBijective
        (fun y : T ⟶ Y ↦ (⟨y ≫ i, (hfac T _).mp ⟨y, rfl⟩⟩ : filtrationGammaSubgroup f m T))
        ⟨fun _ _ h ↦ (cancel_mono i).mp (congrArg Subtype.val h), fun x ↦ by
          obtain ⟨y, hy⟩ := (hfac T x.val).mpr x.property
          exact ⟨y, Subtype.ext hy⟩⟩
      homEquiv_comp := by
        intro T U g y
        apply Subtype.ext
        exact Category.assoc _ _ _ }
  let : GrpObj Y := GrpObj.ofRepresentableBy Y F α
  let H := Grp.mk Y
  let E : yonedaGrp.obj H ≅ F := yonedaGrpObjIsoOfRepresentableBy Y F α
  let incNat : yonedaGrp.obj H ⟶ yonedaGrp.obj G := E.hom ≫ filtrationGammaInclusion f m
  let j : H ⟶ G := yonedaGrpFullyFaithful.preimage incNat
  have hj : j.hom.hom = i := by
    have h := congrArg (fun z : yonedaGrp.obj H ⟶ yonedaGrp.obj G ↦
      (z.app (op Y)).hom (𝟙 Y)) (yonedaGrpFullyFaithful.map_preimage incNat)
    change 𝟙 Y ≫ j.hom.hom = 𝟙 Y ≫ i at h
    simpa only [Category.id_comp] using h
  let : IsClosedImmersion j.hom.hom.left := by rw [hj]; exact hi
  let : Mono j := (Grp.forget _).mono_of_mono_map (Over.mono_of_mono_left j.hom.hom)
  let P := Subobject.mk j
  let e := Subobject.underlyingIso j
  have he : e.hom ≫ j = P.arrow := Subobject.underlyingIso_hom_comp_eq_mk j
  refine ⟨P, ?_, ?_⟩
  · change IsClosedImmersion P.arrow.hom.hom.left
    rw [← he, Grp.comp_hom_hom, Over.comp_left]
    let : IsIso e.hom.hom.hom.left := inferInstanceAs
      (IsIso (((Grp.forget (Over S)) ⋙ (Over.forget S)).map e.hom))
    infer_instance
  · intro B _ _
    rw [← filtrationGammaSubgroup_spec f m B]
    apply Subgroup.ext
    intro x
    rw [mem_subgroupSchemePoints_iff, ← hfac]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y ≫ e.hom.hom.hom, ?_⟩
      rw [Category.assoc, ← hj, ← Grp.comp_hom_hom, he, hy]
    · rintro ⟨y, hy⟩
      refine ⟨y ≫ e.inv.hom.hom, ?_⟩
      have he' : e.inv ≫ P.arrow = j := Subobject.underlyingIso_arrow j
      rw [Category.assoc, ← Grp.comp_hom_hom, he', hj, hy]

set_option backward.isDefEq.respectTransparency false in
/-- The canonical affine presentation over the base field.
This auxiliary definition is deliberately unmarked. -/
def affineSpecOverIso (T : Over S) [IsAffine T.left] :
    specOver ℝ Γ(T.left, ⊤) ≅ T :=
  Over.isoMk T.left.isoSpec.symm (by
    change T.left.isoSpec.inv ≫ T.hom = (specOver ℝ Γ(T.left, ⊤)).hom
    apply (cancel_epi T.left.isoSpec.hom).mp
    simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    change T.hom = T.left.toSpecΓ ≫ Spec.map ((ΓSpecIso RR).inv ≫ T.hom.appTop)
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id])

set_option backward.isDefEq.respectTransparency false in
private theorem filtrationGammaHom_entry_spec (B : Type) [CommRing B] [Algebra ℝ B]
    (x : specOver ℝ B ⟶ G.X) (i j : Fin n) :
    (generalLinearPointHom G.X.left n B f x) i j =
      gammaSpecAlgHom B ((filtrationGammaHom f (specOver ℝ B) x) i j) := by
  exact (congrArg (fun z : Matrix.GeneralLinearGroup (Fin n) B ↦ z i j)
    (generalLinearGammaPoints_spec n B (x ≫ f.hom.hom))).symm

set_option backward.isDefEq.respectTransparency false in
/-- Specialization of cocharacter conjugation is an idempotent endomorphism
of the closed filtration subgroup scheme, with the prescribed block
projection on points over every commutative real algebra.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_cocharacterFiltrationSchemeRetraction [IsAffine G.X.left]
    [IsClosedImmersion f.hom.hom.left] (P : Subobject G)
    (hP : IsClosedSubgroupScheme G P)
    (hpoints : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f m B)
    (c : 𝔾ₘ RR ⟶ G)
    (hc : ∀ u : ℝˣ, (generalLinearRealPointHom G.X.left n f (cocharacterRealMap c u) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ))) :
    ∃ r : (P : Grp (Over S)) ⟶ (P : Grp (Over S)), r ≫ r = r ∧
      ∀ (B : Type) [CommRing B] [Algebra ℝ B]
        (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i j : Fin n),
        (generalLinearPointHom G.X.left n B f (x ≫ (r ≫ P.arrow).hom.hom)) i j =
          if m i = m j then (generalLinearPointHom G.X.left n B f (x ≫ P.arrow.hom.hom)) i j else 0 := by
  classical
  let K : Grp (Over S) := P
  let inc := P.arrow.hom.hom
  let : IsClosedImmersion inc.left := hP
  let : IsAffine K.X.left := isAffine_of_isAffineHom inc.left
  let B := Γ(K.X.left, ⊤)
  let E := affineSpecOverIso K.X
  let v := E.hom ≫ inc
  have hv : v ∈ cocharacterFiltrationAlgebraPoints f m B := by
    rw [← hpoints]
    exact (mem_subgroupSchemePoints_iff G P _ _).mpr ⟨E.hom, rfl⟩
  let g : cocharacterFiltrationAlgebraPoints f m B := ⟨v, hv⟩
  obtain ⟨rB, hrB, _⟩ := exists_cocharacterFiltrationAlgebraRetraction f m B c hc
  have hrv : rB g ∈ cocharacterFiltrationAlgebraPoints f m B := by
    change (generalLinearPointHom G.X.left n B f (rB g) : Matrix (Fin n) (Fin n) B).BlockTriangular
      (fun i ↦ -m i)
    intro i j hlt
    rw [hrB, if_neg (fun he ↦ by simp [he] at hlt)]
  obtain ⟨w, hw⟩ := (mem_subgroupSchemePoints_iff G P (specOver ℝ B) (rB g)).mp
    (by rwa [hpoints])
  let q : K.X ⟶ K.X := E.inv ≫ w
  have hqcomp : E.hom ≫ q ≫ inc = rB g := by
    calc
      _ = (E.hom ≫ q) ≫ inc := (Category.assoc _ _ _).symm
      _ = w ≫ inc := by simp [q]
      _ = rB g := hw
  let a := (gammaSpecAlgHom B).comp (gammaAlgHom RR E.hom)
  have ha : Function.Injective a := by
    let : IsIso E.hom.left := inferInstanceAs (IsIso ((Over.forget S).map E.hom))
    let : IsIso E.hom.left.appTop := inferInstanceAs (IsIso (Scheme.Γ.map E.hom.left.op))
    exact (Scheme.ΓSpecIso (.of B)).commRingCatIsoToRingEquiv.injective.comp
      (ConcreteCategory.bijective_of_isIso E.hom.left.appTop).1
  have hEntry (z : K.X ⟶ G.X) (i j : Fin n) :
      (generalLinearPointHom G.X.left n B f (E.hom ≫ z)) i j =
        a ((filtrationGammaHom f K.X z) i j) := by
    rw [filtrationGammaHom_entry_spec, filtrationGammaHom_entry_precomp]
    rfl
  have hq (i j : Fin n) : (filtrationGammaHom f K.X (q ≫ inc)) i j =
      if m i = m j then (filtrationGammaHom f K.X inc) i j else 0 := by
    apply ha
    rw [← hEntry, hqcomp, hrB]
    by_cases he : m i = m j
    · rw [if_pos he, if_pos he, ← hEntry]
    · rw [if_neg he, if_neg he, map_zero]
  have hpoint (T : Over S) (x : T ⟶ K.X) (i j : Fin n) :
      (filtrationGammaHom f T ((x ≫ q) ≫ inc)) i j =
        if m i = m j then (filtrationGammaHom f T (x ≫ inc)) i j else 0 := by
    rw [Category.assoc, filtrationGammaHom_entry_precomp, hq]
    by_cases he : m i = m j
    · rw [if_pos he, if_pos he, filtrationGammaHom_entry_precomp]
    · rw [if_neg he, if_neg he, map_zero]
  have hι (i j : Fin n) (hlt : -m j < -m i) : (filtrationGammaHom f K.X inc) i j = 0 := by
    apply ha
    rw [← hEntry, map_zero]
    exact g.property hlt
  let endNat : yonedaGrp.obj K ⟶ yonedaGrp.obj K :=
    { app T := GrpCat.ofHom (by
        let mat := (filtrationGammaHom f T.unop).comp (((yonedaGrp.map P.arrow).app T).hom)
        have hmat : Function.Injective mat := (filtrationGammaHom_injective f T.unop).comp
          (subgroupSchemePoints_injective G P T.unop)
        let b : (T.unop ⟶ K.X) →* cocharacterMatrixStabilizer (B := Γ(T.unop.left, ⊤)) m :=
          { toFun := fun x ↦ ⟨mat x, by
              intro i j hlt
              change (filtrationGammaHom f T.unop (x ≫ inc)) i j = 0
              rw [filtrationGammaHom_entry_precomp, hι i j hlt, map_zero]⟩
            map_one' := Subtype.ext mat.map_one
            map_mul' := fun x y ↦ Subtype.ext (mat.map_mul x y) }
        let d := (Matrix.GeneralLinearGroup.map (Polynomial.evalRingHom (0 : Γ(T.unop.left, ⊤)))).comp
          ((cocharacterConjugationFamily m).comp b)
        have hd (x : T.unop ⟶ K.X) : mat (x ≫ q) = d x := by
          apply Units.ext
          apply Matrix.ext
          intro i j
          exact (hpoint T.unop x i j).trans (cocharacterConjugationFamily_eval_zero m (b x) i j).symm
        exact { toFun := fun x ↦ x ≫ q
                map_one' := hmat (by rw [hd, map_one, map_one])
                map_mul' := fun x y ↦ hmat (by
                  change mat ((x * y) ≫ q) = mat ((x ≫ q) * (y ≫ q))
                  calc
                    _ = d (x * y) := hd _
                    _ = d x * d y := d.map_mul _ _
                    _ = mat (x ≫ q) * mat (y ≫ q) :=
                      congrArg₂ (· * ·) (hd x).symm (hd y).symm
                    _ = _ := (mat.map_mul _ _).symm) })
      naturality T U morphism := by
        apply GrpCat.hom_ext
        apply MonoidHom.ext
        intro x
        change (morphism.unop ≫ x) ≫ q = morphism.unop ≫ x ≫ q
        exact Category.assoc _ _ _ }
  let r : K ⟶ K := yonedaGrpFullyFaithful.preimage endNat
  have hr : r.hom.hom = q := by
    have h := congrArg (fun z : yonedaGrp.obj K ⟶ yonedaGrp.obj K ↦
      (z.app (op K.X)).hom (𝟙 K.X)) (yonedaGrpFullyFaithful.map_preimage endNat)
    change 𝟙 K.X ≫ r.hom.hom = 𝟙 K.X ≫ q at h
    simpa only [Category.id_comp] using h
  refine ⟨r, ?_, ?_⟩
  · apply Grp.hom_ext
    rw [Grp.comp_hom_hom, hr]
    let : Mono inc := Over.mono_of_mono_left inc
    apply (cancel_mono inc).mp
    apply filtrationGammaHom_injective f
    apply Units.ext
    apply Matrix.ext
    intro i j
    rw [hpoint K.X q, hq]
    by_cases he : m i = m j <;> simp [he]
  · intro B' _ _ x i j
    rw [Grp.comp_hom_hom, hr, ← Category.assoc, filtrationGammaHom_entry_spec,
      hpoint, filtrationGammaHom_entry_spec]
    by_cases he : m i = m j <;> simp [he, inc]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_subgroupLift_of_specPoints {K : Grp (Over S)} [IsAffine K.X.left]
    (j : K ⟶ G) (Q : Subobject G)
    (h : ∀ (B : Type) [CommRing B] [Algebra ℝ B] (x : specOver ℝ B ⟶ K.X),
      x ≫ j.hom.hom ∈ subgroupSchemePoints G Q (specOver ℝ B)) :
    ∃ p : K ⟶ (Q : Grp (Over S)), p ≫ Q.arrow = j := by
  let B := Γ(K.X.left, ⊤)
  let E := affineSpecOverIso K.X
  obtain ⟨y, hy⟩ := (mem_subgroupSchemePoints_iff G Q (specOver ℝ B) _).mp (h B E.hom)
  let i := Q.arrow.hom.hom
  let v := E.inv ≫ y
  have hv : v ≫ i = j.hom.hom := by
    change (E.inv ≫ y) ≫ Q.arrow.hom.hom = _
    rw [Category.assoc, hy]
    simp
  let : Mono i := inferInstanceAs (Mono ((Grp.forget (Over S)).map Q.arrow))
  let : IsMonHom v :=
    { one_hom := by
        apply (cancel_mono i).mp
        rw [Category.assoc, hv, IsMonHom.one_hom, IsMonHom.one_hom]
      mul_hom := by
        apply (cancel_mono i).mp
        rw [Category.assoc, hv, IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom,
          MonoidalCategory.tensorHom_comp_tensorHom_assoc, hv] }
  exact ⟨Grp.homMk v, Grp.hom_ext _ _ hv⟩

set_option backward.isDefEq.respectTransparency false in
/-- For a fixed cocharacter the closed weight-filtration subgroup scheme
is independent of the choice of faithful diagonal representation.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem cocharacterFiltrationScheme_eq_of_same_cocharacter [IsAffine G.X.left]
    [IsClosedImmersion f.hom.hom.left] {d : ℕ} (g : G ⟶ GeneralLinear.groupScheme ℝ d)
    [IsClosedImmersion g.hom.hom.left] (w : Fin d → ℤ) (c : 𝔾ₘ RR ⟶ G)
    (hf : ∀ u : ℝˣ, (generalLinearRealPointHom G.X.left n f (cocharacterRealMap c u) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ)))
    (hg : ∀ u : ℝˣ, (generalLinearRealPointHom G.X.left d g (cocharacterRealMap c u) :
      Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ w i : ℝˣ) : ℝ)))
    (P Q : Subobject G) (hP : IsClosedSubgroupScheme G P) (hQ : IsClosedSubgroupScheme G Q)
    (hPf : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f m B)
    (hQg : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G Q (specOver ℝ B) = cocharacterFiltrationAlgebraPoints g w B) :
    P = Q := by
  have hpoint (B : Type) [CommRing B] [Algebra ℝ B] (x : specOver ℝ B ⟶ G.X) :
      x ∈ subgroupSchemePoints G P (specOver ℝ B) ↔
      x ∈ subgroupSchemePoints G Q (specOver ℝ B) := by
    rw [hPf, hQg]
    exact (mem_cocharacterFiltrationAlgebraPoints_iff_exists_extension f m B c hf x).trans
      (mem_cocharacterFiltrationAlgebraPoints_iff_exists_extension g w B c hg x).symm
  have hle (U V : Subobject G) (hU : IsClosedSubgroupScheme G U)
      (h : ∀ (B : Type) [CommRing B] [Algebra ℝ B] (x : specOver ℝ B ⟶ G.X),
        x ∈ subgroupSchemePoints G U (specOver ℝ B) →
        x ∈ subgroupSchemePoints G V (specOver ℝ B)) : U ≤ V := by
    let : IsClosedImmersion U.arrow.hom.hom.left := hU
    let : IsAffine (U : Grp (Over S)).X.left := isAffine_of_isAffineHom U.arrow.hom.hom.left
    obtain ⟨q, hq⟩ := exists_subgroupLift_of_specPoints U.arrow V (by
      intro B _ _ x
      exact h B _ ((mem_subgroupSchemePoints_iff G U _ _).mpr ⟨x, rfl⟩))
    exact Subobject.le_of_comm q hq
  exact le_antisymm (hle P Q hP (fun B _ _ x ↦ (hpoint B x).mp))
    (hle Q P hQ (fun B _ _ x ↦ (hpoint B x).mpr))

set_option backward.isDefEq.respectTransparency false in
/-- Specialization on the filtration subgroup splits through the algebraic
centralizer of the cocharacter at any real unit greater than one.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_cocharacterFiltrationCentralizerSplitting [IsAffine G.X.left]
    [IsClosedImmersion f.hom.hom.left] (P : Subobject G)
    (hP : IsClosedSubgroupScheme G P)
    (hpoints : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f m B)
    (c : 𝔾ₘ RR ⟶ G) (u : ℝˣ) (hu : 1 < (u : ℝ))
    (hc : (generalLinearRealPointHom G.X.left n f (cocharacterRealMap c u) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ)))
    (r : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))
    (hr : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
        (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i j : Fin n),
        (generalLinearPointHom G.X.left n B f (x ≫ (r ≫ P.arrow).hom.hom)) i j =
          if m i = m j then (generalLinearPointHom G.X.left n B f (x ≫ P.arrow.hom.hom)) i j else 0) :
    let L := algebraicRealPointCentralizer G (cocharacterRealMap c u)
    ∃ (s : (L : Grp (Over S)) ⟶ (P : Grp (Over S)))
      (p : (P : Grp (Over S)) ⟶ (L : Grp (Over S))),
      s ≫ P.arrow = L.arrow ∧ p ≫ s = r ∧ s ≫ p = 𝟙 (L : Grp (Over S)) ∧
      ∀ (K : Grp (Over S)) (x : K ⟶ (P : Grp (Over S))),
        x ≫ r = x ↔ ∃! y : K ⟶ (L : Grp (Over S)), y ≫ s = x := by
  let L := algebraicRealPointCentralizer G (cocharacterRealMap c u)
  let w (i : Fin n) := (u : ℝ) ^ m i
  have hw : (generalLinearRealPointHom G.X.left n f (cocharacterRealMap c u) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal w := by
    simpa only [w, Units.val_zpow_eq_zpow_val] using hc
  have hblock (B : Type) [CommRing B] [Algebra ℝ B] (x : specOver ℝ B ⟶ G.X) :
      x ∈ subgroupSchemePoints G L (specOver ℝ B) ↔
        ∀ i j, m i ≠ m j → (generalLinearPointHom G.X.left n B f x) i j = 0 := by
    have h := mem_algebraicRealPointCentralizer_iff_diagonal_blocks G f
      (cocharacterRealMap c u) w hw B x
    constructor
    · intro hx i j hij
      exact h.mp hx i j (fun he ↦ hij ((zpow_right_strictMono₀ hu).injective he))
    · intro hx
      exact h.mpr (fun i j hij ↦ hx i j (fun he ↦ hij (congrArg (fun k : ℤ ↦ (u : ℝ)^k) he)))
  let : IsSeparated G.X.hom := inferInstance
  let : IsClosedImmersion L.arrow.hom.hom.left :=
    isClosedSubgroupScheme_algebraicRealPointCentralizer G (cocharacterRealMap c u)
  let : IsAffine (L : Grp (Over S)).X.left := isAffine_of_isAffineHom L.arrow.hom.hom.left
  obtain ⟨s, hs⟩ := exists_subgroupLift_of_specPoints L.arrow P (by
    intro B _ _ x
    rw [hpoints]
    have hx := (hblock B _).mp ((mem_subgroupSchemePoints_iff G L _ _).mpr ⟨x, rfl⟩)
    change (generalLinearPointHom G.X.left n B f (x ≫ L.arrow.hom.hom) :
      Matrix (Fin n) (Fin n) B).BlockTriangular (fun i ↦ -m i)
    intro i j hlt
    exact hx i j (fun he ↦ by simp [he] at hlt))
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsAffine (P : Grp (Over S)).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  obtain ⟨p, hp⟩ := exists_subgroupLift_of_specPoints (r ≫ P.arrow) L (by
    intro B _ _ x
    apply (hblock B _).mpr
    intro i j hij
    rw [hr, if_neg hij])
  have hproj : p ≫ s = r := by
    apply (cancel_mono P.arrow).mp
    rw [Category.assoc, hs, hp]
  have hsec : s ≫ p = 𝟙 (L : Grp (Over S)) := by
    apply (cancel_mono L.arrow).mp
    rw [Category.id_comp, Category.assoc, hp, ← hs, ← Category.assoc s r]
    apply Grp.hom_ext
    let E := affineSpecOverIso (L : Grp (Over S)).X
    apply (cancel_epi E.hom).mp
    let B := Γ((L : Grp (Over S)).X.left, ⊤)
    apply injective_generalLinearPointHom G.X.left n B f
    apply Units.ext
    apply Matrix.ext
    intro i j
    have hb := (hblock B _).mp ((mem_subgroupSchemePoints_iff G L _ _).mpr ⟨E.hom, rfl⟩)
    have he := hr B (E.hom ≫ s.hom.hom) i j
    simp only [Grp.comp_hom_hom, Category.assoc] at he ⊢
    rw [he]
    have hs' := congrArg (fun k : (L : Grp (Over S)) ⟶ G ↦ k.hom.hom) hs
    simp only [Grp.comp_hom_hom] at hs'
    rw [hs']
    by_cases hij : m i = m j
    · rw [if_pos hij]
    · rw [if_neg hij, hb i j hij]
  refine ⟨s, p, hs, hproj, hsec, fun K x ↦ ?_⟩
  constructor
  · intro hx
    refine ⟨x ≫ p, ?_, fun y hy ↦ ?_⟩
    · change (x ≫ p) ≫ s = x
      rw [Category.assoc, hproj, hx]
    · change y ≫ s = x at hy
      rw [← hy, Category.assoc, hsec, Category.comp_id]
  · rintro ⟨y, hy, _⟩
    change y ≫ s = x at hy
    rw [← hy, Category.assoc, ← hproj, ← Category.assoc s p, hsec, Category.id_comp]


end Langlands.RealCoveringGroups
