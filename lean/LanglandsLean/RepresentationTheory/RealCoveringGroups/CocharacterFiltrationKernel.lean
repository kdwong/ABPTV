import LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationSubgroup

/-!
# The specialization kernel and its scalar action

The home entry is `unitary_shimura.cocharacter_conjugation`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite TauCeti
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgHomPointsPresheaf Langlands.Tori
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR

attribute [local instance] Langlands.Tori.realSectionAlgebra originalCompactComponentsOver originalCompactComponentsGrpObj

variable {G : Grp (Over S)} {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n)
  (m : Fin n → ℤ)

open CategoryTheory.CartesianMonoidalCategory in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
private theorem mem_specializationKernel_iff {K : Grp (Over S)} (r : K ⟶ K)
    (T : Over S) (x : T ⟶ K.X) :
    x ∈ subgroupSchemePoints K (equalizerSubobject r (0 : K ⟶ K)) T ↔
      x ≫ r.hom.hom = 1 := by
  rw [mem_subgroupSchemePoints_equalizer_iff]
  have h : x ≫ (0 : K ⟶ K).hom.hom = 1 := by
    change x ≫ (toUnit _ ≫ η) = _
    rw [comp_toUnit_assoc]
    rfl
  rw [h]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Multiplication identifies the underlying scheme of a split retraction
with the product of the kernel and the section. The projection to the
second factor is the retraction.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_specializationKernel_productIso {K L : Grp (Over S)}
    (r : K ⟶ K) (s : L ⟶ K) (p : K ⟶ L)
    (hps : p ≫ s = r) (hsp : s ≫ p = 𝟙 L) :
    let U := equalizerSubobject r (0 : K ⟶ K)
    ∃ e : ((U : Grp (Over S)).X ⨯ L.X) ≅ K.X,
      e.hom = (Limits.prod.fst ≫ U.arrow.hom.hom) * (Limits.prod.snd ≫ s.hom.hom) ∧
      e.inv ≫ Limits.prod.snd = p.hom.hom := by
  let U := equalizerSubobject r (0 : K ⟶ K)
  let i := U.arrow.hom.hom
  let p' := p.hom.hom
  let s' := s.hom.hom
  let : IsMonHom p' := inferInstanceAs (IsMonHom p.hom.hom)
  let : IsMonHom s' := inferInstanceAs (IsMonHom s.hom.hom)
  let : Mono i := inferInstanceAs (Mono ((Grp.forget (Over S)).map U.arrow))
  have hp : p' ≫ s' = r.hom.hom := by
    simpa only [Grp.comp_hom_hom] using congrArg (fun j : K ⟶ K ↦ j.hom.hom) hps
  have hs : s' ≫ p' = 𝟙 L.X := by
    simpa only [Grp.comp_hom_hom, Grp.id_hom_hom] using
      congrArg (fun j : L ⟶ L ↦ j.hom.hom) hsp
  let w : K.X ⟶ K.X := 𝟙 K.X * (p' ≫ s')⁻¹
  have hwp : w ≫ p' = 1 := by
    dsimp only [w]
    rw [MonObj.mul_comp, GrpObj.inv_comp, Category.id_comp, Category.assoc, hs,
      Category.comp_id, mul_inv_cancel]
  have hwr : w ≫ r.hom.hom = 1 := by
    rw [← hp, ← Category.assoc, hwp, MonObj.one_comp]
  obtain ⟨q, hq⟩ := (mem_subgroupSchemePoints_iff K U K.X w).mp
    ((mem_specializationKernel_iff r K.X w).mpr hwr)
  have hir : i ≫ r.hom.hom = 1 :=
    (mem_specializationKernel_iff r (U : Grp (Over S)).X i).mp
      ((mem_subgroupSchemePoints_iff K U _ i).mpr ⟨𝟙 _, Category.id_comp _⟩)
  have hip : i ≫ p' = 1 := by
    have h := congrArg (fun j : (U : Grp (Over S)).X ⟶ K.X ↦ j ≫ p') hir
    simpa only [← hp, Category.assoc, hs, Category.comp_id, MonObj.one_comp] using h
  let F : (U : Grp (Over S)).X ⨯ L.X ⟶ K.X :=
    (Limits.prod.fst ≫ i) * (Limits.prod.snd ≫ s')
  let E : K.X ⟶ (U : Grp (Over S)).X ⨯ L.X := Limits.prod.lift q p'
  have hEp : E ≫ Limits.prod.snd = p' := Limits.prod.lift_snd _ _
  have hFp : F ≫ p' = Limits.prod.snd := by
    simp only [F, MonObj.mul_comp, Category.assoc, hip, MonObj.comp_one, hs,
      Category.comp_id, one_mul]
  refine ⟨⟨F, E, ?_, ?_⟩, rfl, hEp⟩
  · apply Limits.prod.hom_ext
    · simp only [Category.assoc, E, Limits.prod.lift_fst, Category.id_comp]
      apply (cancel_mono i).mp
      rw [Category.assoc, hq]
      dsimp only [w]
      rw [MonObj.comp_mul, Category.comp_id, GrpObj.comp_inv, ← Category.assoc, hFp]
      exact mul_inv_cancel_right _ _
    · change (F ≫ E) ≫ Limits.prod.snd = 𝟙 _ ≫ Limits.prod.snd
      rw [Category.assoc, hEp, Category.id_comp]
      exact hFp
  · dsimp only [F, E]
    rw [MonObj.comp_mul, ← Category.assoc, Limits.prod.lift_fst, ← Category.assoc,
      Limits.prod.lift_snd, hq]
    exact inv_mul_cancel_right _ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The kernel of specialization is a closed normal subgroup scheme of
the filtration subgroup. Its points have identity matrix entries at
all pairs with row weight at most column weight.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem cocharacterFiltrationScheme_specializationKernel [IsAffine G.X.left]
    [IsClosedImmersion f.hom.hom.left] (P : Subobject G)
    (hP : IsClosedSubgroupScheme G P)
    (hpoints : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f m B)
    (r : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))
    (hr : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
        (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i k : Fin n),
        (generalLinearPointHom G.X.left n B f (x ≫ (r ≫ P.arrow).hom.hom)) i k =
          if m i = m k then (generalLinearPointHom G.X.left n B f (x ≫ P.arrow.hom.hom)) i k else 0) :
    let K := (P : Grp (Over S))
    let U := equalizerSubobject r (0 : K ⟶ K)
    IsClosedSubgroupScheme K U ∧ IsNormalSubgroupScheme K U ∧
      ∀ (B : Type) [CommRing B] [Algebra ℝ B] (x : specOver ℝ B ⟶ K.X),
        x ∈ subgroupSchemePoints K U (specOver ℝ B) ↔
          ∀ i k, m i ≤ m k →
            (generalLinearPointHom G.X.left n B f (x ≫ P.arrow.hom.hom)) i k =
              (1 : Matrix (Fin n) (Fin n) B) i k := by
  let K := (P : Grp (Over S))
  let U := equalizerSubobject r (0 : K ⟶ K)
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsAffine K.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : IsSeparated K.X.hom := inferInstance
  refine ⟨isClosedSubgroupScheme_equalizer K r (0 : K ⟶ K), ?_, ?_⟩
  · intro T
    let rT : (T ⟶ K.X) →* (T ⟶ K.X) := ((yonedaGrp.map r).app (op T)).hom
    have h : subgroupSchemePoints K U T = rT.ker := by
      ext x
      exact mem_specializationKernel_iff r T x
    rw [h]
    exact rT.normal_ker
  · intro B _ _ x
    rw [mem_specializationKernel_iff]
    let ρ := generalLinearPointHom G.X.left n B f
    constructor
    · intro hx i k hle
      rcases lt_or_eq_of_le hle with hlt | he
      · have hpt : x ≫ P.arrow.hom.hom ∈ subgroupSchemePoints G P (specOver ℝ B) :=
          (mem_subgroupSchemePoints_iff G P _ _).mpr ⟨x, rfl⟩
        rw [hpoints] at hpt
        change (ρ (x ≫ P.arrow.hom.hom) : Matrix (Fin n) (Fin n) B).BlockTriangular
          (fun i ↦ -m i) at hpt
        exact (hpt (neg_lt_neg hlt)).trans (Matrix.one_apply_ne (fun h ↦ hlt.ne (congrArg m h))).symm
      · have hcomp : x ≫ (r ≫ P.arrow).hom.hom = 1 := by
          rw [Grp.comp_hom_hom, ← Category.assoc, hx, MonObj.one_comp]
        have h := hr B x i k
        rw [hcomp, map_one, Units.val_one, if_pos he] at h
        exact h.symm
    · intro hx
      apply subgroupSchemePoints_injective G P (specOver ℝ B)
      apply injective_generalLinearPointHom G.X.left n B f
      change ρ ((x ≫ r.hom.hom) ≫ P.arrow.hom.hom) = ρ (1 ≫ P.arrow.hom.hom)
      rw [MonObj.one_comp, map_one, Category.assoc, ← Grp.comp_hom_hom]
      apply Units.ext
      apply Matrix.ext
      intro i k
      change (ρ (x ≫ (r ≫ P.arrow).hom.hom)) i k = (1 : Matrix (Fin n) (Fin n) B) i k
      rw [hr]
      by_cases he : m i = m k
      · rw [if_pos he]
        exact hx i k he.le
      · rw [if_neg he, Matrix.one_apply_ne (fun h ↦ he (congrArg m h))]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Cocharacter conjugation of any specialization-kernel point extends to
an affine-line curve in the kernel itself. Its values at zero and one are
the identity and the original point, respectively.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_specializationKernel_conjugationCurve [IsAffine G.X.left]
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
    let K := (P : Grp (Over S))
    let U := equalizerSubobject r (0 : K ⟶ K)
    let j := U.arrow.hom.hom ≫ P.arrow.hom.hom
    ∀ (B : Type) [CommRing B] [Algebra ℝ B] (x : specOver ℝ B ⟶ (U : Grp (Over S)).X),
      ∃ v : specOver ℝ (Polynomial B) ⟶ (U : Grp (Over S)).X,
        specOverHom ℝ ((Polynomial.aeval (0 : B) : Polynomial B →ₐ[B] B).restrictScalars ℝ) ≫ v = 1 ∧
        specOverHom ℝ ((Polynomial.aeval (1 : B) : Polynomial B →ₐ[B] B).restrictScalars ℝ) ≫ v = x ∧
        ∀ a : ℝˣ, specOverHom ℝ ((Polynomial.aeval (algebraMap ℝ B (a : ℝ)) :
          Polynomial B →ₐ[B] B).restrictScalars ℝ) ≫ v ≫ j =
          let t := specOverHom ℝ (Algebra.ofId ℝ B) ≫ cocharacterRealMap c a
          t * (x ≫ j) * t⁻¹ := by
  let K := (P : Grp (Over S))
  let U := equalizerSubobject r (0 : K ⟶ K)
  let j := U.arrow.hom.hom ≫ P.arrow.hom.hom
  obtain ⟨_, _, hkernel⟩ :=
    cocharacterFiltrationScheme_specializationKernel f m P hP hpoints r hr
  dsimp only
  intro B _ _ x
  let ρ := generalLinearPointHom G.X.left n B f
  let y := x ≫ j
  have hy : y ∈ cocharacterFiltrationAlgebraPoints f m B := by
    rw [← hpoints]
    exact (mem_subgroupSchemePoints_iff G P _ _).mpr ⟨x ≫ U.arrow.hom.hom, Category.assoc _ _ _⟩
  have hx : x ≫ U.arrow.hom.hom ∈ subgroupSchemePoints K U (specOver ℝ B) :=
    (mem_subgroupSchemePoints_iff K U _ _).mpr ⟨x, rfl⟩
  have hy_mat (i k : Fin n) (h : m i ≤ m k) :
      (ρ y) i k = (1 : Matrix (Fin n) (Fin n) B) i k := by
    change (ρ (x ≫ U.arrow.hom.hom ≫ P.arrow.hom.hom)) i k = _
    rw [← Category.assoc]
    exact (hkernel B _).mp hx i k h
  let g : cocharacterFiltrationAlgebraPoints f m B := ⟨y, hy⟩
  obtain ⟨curve, hpoly, hunit, hzero⟩ :=
    exists_cocharacterFiltrationAlgebraConjugationCurve_with_matrix f m B c hc g
  have hcurve_mat (i k : Fin n) (h : m i ≤ m k) :
      (generalLinearPointHom G.X.left n (Polynomial B) f curve) i k =
        (1 : Matrix (Fin n) (Fin n) (Polynomial B)) i k := by
    rw [hpoly]
    change Polynomial.C ((ρ y) i k) * Polynomial.X ^ (m i - m k).toNat = _
    rw [hy_mat i k h, Int.toNat_eq_zero.mpr (sub_nonpos.mpr h), pow_zero, mul_one]
    by_cases he : i = k <;> simp [Matrix.one_apply, he]
  have hcurveP : curve ∈ subgroupSchemePoints G P (specOver ℝ (Polynomial B)) := by
    rw [hpoints]
    change (generalLinearPointHom G.X.left n (Polynomial B) f curve :
      Matrix (Fin n) (Fin n) (Polynomial B)).BlockTriangular (fun i ↦ -m i)
    intro i k hik
    have hlt := neg_lt_neg_iff.mp hik
    exact (hcurve_mat i k hlt.le).trans (Matrix.one_apply_ne (fun he ↦ hlt.ne (congrArg m he)))
  obtain ⟨p, hp⟩ := (mem_subgroupSchemePoints_iff G P _ curve).mp hcurveP
  have hpU : p ∈ subgroupSchemePoints K U (specOver ℝ (Polynomial B)) := by
    apply (hkernel (Polynomial B) p).mpr
    intro i k hik
    rw [hp]
    exact hcurve_mat i k hik
  obtain ⟨v, hv⟩ := (mem_subgroupSchemePoints_iff K U _ p).mp hpU
  have hinc : v ≫ j = curve := by
    change v ≫ U.arrow.hom.hom ≫ P.arrow.hom.hom = _
    rw [← Category.assoc, hv, hp]
  let : Mono U.arrow.hom.hom := inferInstanceAs (Mono ((Grp.forget (Over S)).map U.arrow))
  let : Mono P.arrow.hom.hom := inferInstanceAs (Mono ((Grp.forget (Over S)).map P.arrow))
  let : Mono j := inferInstanceAs (Mono (U.arrow.hom.hom ≫ P.arrow.hom.hom))
  let : IsMonHom j := inferInstanceAs (IsMonHom (U.arrow.hom.hom ≫ P.arrow.hom.hom))
  refine ⟨v, ?_, ?_, fun a ↦ ?_⟩
  · apply (cancel_mono j).mp
    rw [Category.assoc, hinc, MonObj.one_comp]
    apply injective_generalLinearPointHom G.X.left n B f
    rw [map_one]
    apply Units.ext
    apply Matrix.ext
    intro i k
    change (ρ (specOverHom ℝ ((Polynomial.aeval (0 : B) :
      Polynomial B →ₐ[B] B).restrictScalars ℝ) ≫ curve)) i k =
        (1 : Matrix (Fin n) (Fin n) B) i k
    rw [hzero]
    by_cases he : m i = m k
    · rw [if_pos he]
      exact hy_mat i k he.le
    · rw [if_neg he, Matrix.one_apply_ne (fun e ↦ he (congrArg m e))]
  · apply (cancel_mono j).mp
    rw [Category.assoc, hinc]
    simpa only [Units.val_one, map_one, MonObj.comp_one, inv_one, one_mul, mul_one] using hunit 1
  · rw [hinc]
    exact hunit a

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Scalar evaluation acts by group endomorphisms of the actual
specialization kernel, and the parameter zero sends every point to one.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_specializationKernel_algebraAction [IsAffine G.X.left]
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
          if m i = m k then (generalLinearPointHom G.X.left n B f (x ≫ P.arrow.hom.hom)) i k else 0)
    (B : Type) [CommRing B] [Algebra ℝ B] :
    let K := (P : Grp (Over S))
    let U := equalizerSubobject r (0 : K ⟶ K)
    let j := U.arrow.hom.hom ≫ P.arrow.hom.hom
    let V := (specOver ℝ B ⟶ (U : Grp (Over S)).X)
    ∃ τ : B →* Monoid.End V,
      (∀ (t : B) (x : V) (i k : Fin n),
        (generalLinearPointHom G.X.left n B f (τ t x ≫ j)) i k =
          (generalLinearPointHom G.X.left n B f (x ≫ j)) i k * t ^ (m i - m k).toNat) ∧
      (∀ x : V, τ 0 x = 1) ∧
      ∀ (a : ℝˣ) (x : V),
        τ (algebraMap ℝ B (a : ℝ)) x ≫ j =
          let q := specOverHom ℝ (Algebra.ofId ℝ B) ≫ cocharacterRealMap c a
          q * (x ≫ j) * q⁻¹ := by
  let K := (P : Grp (Over S))
  let U := equalizerSubobject r (0 : K ⟶ K)
  let T := specOver ℝ B
  let V := (T ⟶ (U : Grp (Over S)).X)
  let j := U.arrow.hom.hom ≫ P.arrow.hom.hom
  let W := cocharacterFiltrationAlgebraPoints f m B
  let ρ := generalLinearPointHom G.X.left n B f
  let iU : V →* (T ⟶ K.X) := ((yonedaGrp.map U.arrow).app (op T)).hom
  let iP : (T ⟶ K.X) →* (T ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op T)).hom
  let J : V →* W := (iP.comp iU).codRestrict W (fun x ↦ by
    change (iP.comp iU) x ∈ cocharacterFiltrationAlgebraPoints f m B
    rw [← hpoints]
    exact (mem_subgroupSchemePoints_iff G P T _).mpr ⟨iU x, rfl⟩)
  have hJ : Function.Injective J := fun x y h ↦
    subgroupSchemePoints_injective K U T
      (subgroupSchemePoints_injective G P T (congrArg Subtype.val h))
  have hJval (x : V) : (J x).val = x ≫ j := by
    change (x ≫ U.arrow.hom.hom) ≫ P.arrow.hom.hom = x ≫ U.arrow.hom.hom ≫ P.arrow.hom.hom
    exact Category.assoc _ _ _
  obtain ⟨_, _, hkernel⟩ :=
    cocharacterFiltrationScheme_specializationKernel f m P hP hpoints r hr
  obtain ⟨σ, hσ, hunit⟩ := exists_cocharacterFiltrationAlgebraAction f m B c hc
  have hidentity (x : V) (i k : Fin n) (h : m i ≤ m k) :
      (ρ (J x).val) i k = (1 : Matrix (Fin n) (Fin n) B) i k := by
    have hmem : iU x ∈ subgroupSchemePoints K U T :=
      (mem_subgroupSchemePoints_iff K U T _).mpr ⟨x, rfl⟩
    exact (hkernel B (iU x)).mp hmem i k h
  have hlift (t : B) (x : V) : ∃ y : V, J y = σ t (J x) := by
    have hp : (σ t (J x)).val ∈ subgroupSchemePoints G P T := by
      rw [hpoints]
      exact (σ t (J x)).property
    obtain ⟨p, hp⟩ := (mem_subgroupSchemePoints_iff G P T _).mp hp
    have hpU : p ∈ subgroupSchemePoints K U T := by
      apply (hkernel B p).mpr
      intro i k h
      rw [hp, hσ, hidentity x i k h, Int.toNat_eq_zero.mpr (sub_nonpos.mpr h), pow_zero, mul_one]
    obtain ⟨y, hy⟩ := (mem_subgroupSchemePoints_iff K U T p).mp hpU
    refine ⟨y, Subtype.ext ?_⟩
    change (y ≫ U.arrow.hom.hom) ≫ P.arrow.hom.hom = _
    rw [hy, hp]
  choose act hact using hlift
  let τ (t : B) : Monoid.End V :=
    { toFun := act t
      map_one' := hJ (by rw [hact, map_one J, map_one])
      map_mul' := fun x y ↦ hJ (by
        rw [map_mul J, hact, hact, hact, map_mul J, map_mul]) }
  let action : B →* Monoid.End V :=
    { toFun := τ
      map_one' := by
        ext x : 1
        apply hJ
        change J (act 1 x) = J x
        rw [hact, map_one]
        rfl
      map_mul' := fun t u ↦ by
        ext x : 1
        apply hJ
        change J (act (t * u) x) = J (act t (act u x))
        rw [hact, hact, hact, map_mul]
        rfl }
  refine ⟨action, ?_, ?_, ?_⟩
  · intro t x i k
    change (ρ (act t x ≫ j)) i k = _
    rw [← hJval, hact, hσ, hJval]
  · intro x
    apply hJ
    change J (act 0 x) = J 1
    rw [hact, map_one J]
    apply Subtype.ext
    apply injective_generalLinearPointHom G.X.left n B f
    apply Units.ext
    apply Matrix.ext
    intro i k
    change (ρ (σ 0 (J x)).val) i k = (ρ (1 : T ⟶ G.X)) i k
    rw [hσ, map_one]
    by_cases h : m i ≤ m k
    · rw [hidentity x i k h, Int.toNat_eq_zero.mpr (sub_nonpos.mpr h), pow_zero, mul_one]
      rfl
    · have hpos : (m i - m k).toNat ≠ 0 := by omega
      rw [zero_pow hpos, mul_zero]
      exact (Matrix.one_apply_ne (fun he ↦ h (by rw [he]))).symm
  · intro a x
    change act (algebraMap ℝ B (a : ℝ)) x ≫ j = _
    rw [← hJval, hact, hunit, hJval]

set_option backward.isDefEq.respectTransparency false in
/-- The scalar action on the specialization kernel is compatible with every
homomorphism of coefficient algebras.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem specializationKernel_algebraAction_natural [IsClosedImmersion f.hom.hom.left]
    (P : Subobject G) (r : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))
    (B D : Type) [CommRing B] [Algebra ℝ B] [CommRing D] [Algebra ℝ D] (a : B →ₐ[ℝ] D) :
    let U := equalizerSubobject r (0 : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))
    let j := U.arrow.hom.hom ≫ P.arrow.hom.hom
    let VB := (specOver ℝ B ⟶ (U : Grp (Over S)).X)
    let VD := (specOver ℝ D ⟶ (U : Grp (Over S)).X)
    ∀ (σ : B →* Monoid.End VB) (τ : D →* Monoid.End VD),
      (∀ (t : B) (x : VB) (i k : Fin n),
        (generalLinearPointHom G.X.left n B f (σ t x ≫ j)) i k =
          (generalLinearPointHom G.X.left n B f (x ≫ j)) i k * t ^ (m i - m k).toNat) →
      (∀ (t : D) (x : VD) (i k : Fin n),
        (generalLinearPointHom G.X.left n D f (τ t x ≫ j)) i k =
          (generalLinearPointHom G.X.left n D f (x ≫ j)) i k * t ^ (m i - m k).toNat) →
      ∀ (t : B) (x : VB), specOverHom ℝ a ≫ σ t x = τ (a t) (specOverHom ℝ a ≫ x) := by
  let U := equalizerSubobject r (0 : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))
  let j := U.arrow.hom.hom ≫ P.arrow.hom.hom
  let : Mono U.arrow.hom.hom := inferInstanceAs (Mono ((Grp.forget (Over S)).map U.arrow))
  let : Mono P.arrow.hom.hom := inferInstanceAs (Mono ((Grp.forget (Over S)).map P.arrow))
  let : Mono j := inferInstanceAs (Mono (U.arrow.hom.hom ≫ P.arrow.hom.hom))
  dsimp only
  intro σ τ hσ hτ t x
  have hmap (y : specOver ℝ B ⟶ G.X) (i k : Fin n) :
      (generalLinearPointHom G.X.left n D f (specOverHom ℝ a ≫ y)) i k =
        a ((generalLinearPointHom G.X.left n B f y) i k) := by
    change (GeneralLinear.schemePointsMulEquiv n D
      ((specOverHom ℝ a ≫ y) ≫ f.hom.hom)) i k = _
    have he := GeneralLinear.schemePointsMulEquiv_mapValue n B a (y ≫ f.hom.hom)
    change GeneralLinear.schemePointsMulEquiv n D (specOverHom ℝ a ≫ y ≫ f.hom.hom) = _ at he
    rw [Category.assoc, he]
    rfl
  apply (cancel_mono j).mp
  apply injective_generalLinearPointHom G.X.left n D f
  apply Units.ext
  apply Matrix.ext
  intro i k
  change (generalLinearPointHom G.X.left n D f ((specOverHom ℝ a ≫ σ t x) ≫ j)) i k =
    (generalLinearPointHom G.X.left n D f (τ (a t) (specOverHom ℝ a ≫ x) ≫ j)) i k
  rw [Category.assoc, hmap, hσ, hτ, Category.assoc, hmap, map_mul, map_pow]

end Langlands.RealCoveringGroups
