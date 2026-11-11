import LanglandsLean.AlgebraicGeometry.RealPointsClosedImmersion
import LanglandsLean.AlgebraicGroups.Tori.SplitTorusRealPoints
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DiagonalExponentialTorus
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecializationGroupComparison
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Square real points in a complexified split torus

The complexification is the actual scheme pullback along the spectrum of
the scalar inclusion. Separation of regular functions by square real
points is preserved in that pullback and in the base-changed subgroup.

## Knowledge base

The home entry is `unitary_shimura.algebraic_cartan_lie_comparison`.
-/

noncomputable section

open AlgebraicGeometry Scheme CategoryTheory CategoryTheory.Limits
open Langlands.AlgebraicGeometry Langlands.Tori Langlands.ReductiveGroups TauCeti
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "C" => CommRingCat.of ℂ
local notation "iRC" => CommRingCat.ofHom (algebraMap ℝ ℂ)
local notation "bRC" => Spec.map iRC

private theorem specOver_self_hom (k : Type) [Field k] :
    (specOver k k).hom = 𝟙 (Spec (CommRingCat.of k)) := by
  change Spec.map (CommRingCat.ofHom (algebraMap k k)) = _
  rw [show algebraMap k k = RingHom.id k from rfl, CommRingCat.ofHom_id, Spec.map_id]

/-- The complex point of the actual pullback corresponding to a complex
point of the original scheme over the real base. -/
def pointOfComplexification (X : Over (Spec R)) (p : specOver ℝ ℂ ⟶ X) :
    specOver ℂ ℂ ⟶ (Over.pullback bRC).obj X := by
  let q : Spec C ⟶ X.left := p.left
  have hq : q ≫ X.hom = (𝟙 (Spec C)) ≫ bRC := by
    rw [Category.id_comp]
    exact Over.w p
  refine Over.homMk (pullback.lift q (𝟙 (Spec C)) hq) ?_
  exact (pullback.lift_snd q (𝟙 (Spec C)) hq).trans (specOver_self_hom ℂ).symm

@[simp, reassoc]
theorem pointOfComplexification_fst (X : Over (Spec R))
    (p : specOver ℝ ℂ ⟶ X) :
    (pointOfComplexification X p).left ≫ pullback.fst X.hom bRC = p.left := by
  dsimp only [pointOfComplexification, Over.homMk_left]
  exact pullback.lift_fst _ _ _

@[simp, reassoc]
private theorem pointOfComplexification_snd (X : Over (Spec R))
    (p : specOver ℝ ℂ ⟶ X) :
    (pointOfComplexification X p).left ≫ pullback.snd X.hom bRC = 𝟙 _ := by
  dsimp only [pointOfComplexification, Over.homMk_left]
  exact pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem pointOfComplexification_natural {X Y : Over (Spec R)} (f : X ⟶ Y)
    (p : specOver ℝ ℂ ⟶ X) :
    pointOfComplexification X p ≫ (Over.pullback bRC).map f =
      pointOfComplexification Y (p ≫ f) := by
  apply Over.OverMorphism.ext
  change (pointOfComplexification X p).left ≫ ((Over.pullback bRC).map f).left = _
  apply pullback.hom_ext
  · simp only [Over.pullback_map_left, Category.assoc, pullback.lift_fst,
      pointOfComplexification_fst_assoc, pointOfComplexification_fst, Over.comp_left]
  · simp [Over.pullback_map_left]

private theorem exists_one_tmul_add_I_tmul {A : Type*} [AddCommGroup A] [Module ℝ A]
    (y : ℂ ⊗[ℝ] A) : ∃ a b : A, y = (1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b := by
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul z a =>
    refine ⟨z.re • a, z.im • a, ?_⟩
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    simp [Algebra.smul_def]
  | add y z hy hz =>
    obtain ⟨a, b, rfl⟩ := hy
    obtain ⟨c, d, rfl⟩ := hz
    exact ⟨a + c, b + d, by rw [TensorProduct.tmul_add, TensorProduct.tmul_add, add_add_add_comm]⟩

set_option backward.isDefEq.respectTransparency false in
/-- On real points, every regular function of the affine complexification
is the sum of a real regular function and the product of the imaginary unit with a real regular function. -/
theorem exists_eval_complexified_point_decomposition
    (X : Over (Spec R)) [IsAffine X.left]
    (a : Γ(((Over.pullback bRC).obj X).left, ⊤)) :
    ∃ r s : Γ(X.left, ⊤), (r = 0 → s = 0 → a = 0) ∧
      ∀ p : specOver ℝ ℝ ⟶ X,
        (ΓSpecIso C).hom ((pointOfComplexification X
          (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ p)).left.appTop a) =
        ((ΓSpecIso R).hom (p.left.appTop r) : ℂ) +
          Complex.I * ((ΓSpecIso R).hom (p.left.appTop s) : ℂ) := by
  let f := X.hom
  let A := (Γ(X.left, ⊤) : Type)
  let : Algebra ℝ A := AlgHomPointsPresheaf.gammaAlgebra R X
  let B := ℂ ⊗[ℝ] A
  let f' := Spec.map (CommRingCat.ofHom (algebraMap ℝ A))
  have h : X.left.isoSpec.inv ≫ f = f' := by
    change X.left.isoSpec.inv ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap ℝ A))
    rw [← Scheme.isoSpec_inv_naturality, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  let k := pullback.map f bRC f' bRC X.left.isoSpec.hom (𝟙 _) (𝟙 _)
    (by rw [← h, Iso.hom_inv_id_assoc, Category.comp_id]) (by simp)
  let e : pullback f bRC ≅ Spec (.of B) :=
    asIso k ≪≫ pullbackSymmetry f' bRC ≪≫ pullbackSpecIso ℝ ℂ A
  let jL : C ⟶ CommRingCat.of B := CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  let jR : CommRingCat.of A ⟶ CommRingCat.of B :=
    CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
  have hL : e.hom ≫ Spec.map jL = pullback.snd f bRC := by
    simp [e, k, jL, f']
  have hR : e.hom ≫ Spec.map jR = pullback.fst f bRC ≫ X.left.isoSpec.hom := by
    simp [e, k, jR, f']
  let g (z : specOver ℝ ℝ ⟶ X) := pointOfComplexification X (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ z)
  let a' : B := (ΓSpecIso (.of B)).hom (e.inv.appTop a)
  have ha' : e.hom.appTop ((ΓSpecIso (.of B)).inv a') = a := by
    dsimp only [a']
    rw [Iso.hom_inv_id_apply]
    have h := congrArg Scheme.Hom.appTop e.hom_inv_id
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at h
    exact congrArg (fun m : CommRingCat.of _ ⟶ CommRingCat.of _ ↦ m a) h
  let eval (z : specOver ℝ ℝ ⟶ X) : B →+* ℂ :=
    ((ΓSpecIso (.of B)).inv ≫ ((g z).left ≫ e.hom).appTop ≫ (ΓSpecIso C).hom).hom
  have eval_comp (z : specOver ℝ ℝ ⟶ X) (D : CommRingCat) (l : D ⟶ CommRingCat.of B) (x : D) :
      eval z (l x) = (ΓSpecIso C).hom
        (((g z).left ≫ e.hom ≫ Spec.map l).appTop ((ΓSpecIso D).inv x)) := by
    let q : Spec C ⟶ Spec (.of B) := (g z).left ≫ e.hom
    have hq : l ≫ (ΓSpecIso (.of B)).inv ≫ q.appTop ≫ (ΓSpecIso C).hom =
        (ΓSpecIso D).inv ≫ (q ≫ Spec.map l).appTop ≫ (ΓSpecIso C).hom := by
      simp only [Scheme.ΓSpecIso_inv_naturality_assoc, Scheme.Hom.comp_appTop, Category.assoc]
    exact congrArg (fun u : D ⟶ C ↦ u x) hq
  have eval_left (z : specOver ℝ ℝ ⟶ X) (c : ℂ) : eval z (jL c) = c := by
    rw [eval_comp, hL, pointOfComplexification_snd]
    change (ΓSpecIso C).hom (Scheme.Hom.appTop (𝟙 (Spec C)) ((ΓSpecIso C).inv c)) = c
    rw [Scheme.Hom.id_appTop, CommRingCat.id_apply, Iso.inv_hom_id_apply]
  have eval_right (z : specOver ℝ ℝ ⟶ X) (r : A) :
      eval z (jR r) = ((ΓSpecIso R).hom (z.left.appTop r) : ℂ) := by
    rw [eval_comp, hR, pointOfComplexification_fst_assoc]
    let pz : Spec R ⟶ X.left := z.left
    let m : CommRingCat.of A ⟶ C := pz.appTop ≫ (ΓSpecIso R).hom ≫ iRC
    change (ΓSpecIso C).hom ((bRC ≫ pz ≫ X.left.isoSpec.hom).appTop
      ((ΓSpecIso (.of A)).inv r)) = _
    have hq : bRC ≫ pz ≫ X.left.isoSpec.hom = Spec.map m := by
      rw [← Scheme.isoSpec_hom_naturality pz, Scheme.isoSpec_Spec_hom, Spec.map_comp,
        Spec.map_comp, Category.assoc]
    rw [hq]
    change ((Spec.map m).appTop ≫ (ΓSpecIso C).hom) ((ΓSpecIso (.of A)).inv r) = _
    rw [Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply, Iso.inv_hom_id_apply]
    rfl
  obtain ⟨r, s, hrs⟩ := exists_one_tmul_add_I_tmul a'
  refine ⟨r, s, ?_, ?_⟩
  · intro hr hs
    rw [hrs, hr, hs] at ha'
    simpa using ha'.symm
  · intro z
    have htr : jR r = (1 : ℂ) ⊗ₜ[ℝ] r := rfl
    have hts : jL Complex.I * jR s = Complex.I ⊗ₜ[ℝ] s := by
      change (Complex.I ⊗ₜ[ℝ] (1 : A)) * ((1 : ℂ) ⊗ₜ[ℝ] s) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have he : eval z a' = (ΓSpecIso C).hom ((g z).left.appTop a) := by
      change (ΓSpecIso C).hom (((g z).left ≫ e.hom).appTop
        ((ΓSpecIso (.of B)).inv a')) = _
      rw [Scheme.Hom.comp_appTop]
      change (ΓSpecIso C).hom ((g z).left.appTop (e.hom.appTop
        ((ΓSpecIso (.of B)).inv a'))) = _
      rw [ha']
    rw [hrs, ← htr, ← hts] at he
    exact he.symm.trans (by simp only [map_add, map_mul, eval_left, eval_right])


private theorem complexPoint_mem_basicOpen {Y : Scheme}
    (q : Spec C ⟶ Y) (a : Γ(Y, ⊤)) :
    q (IsLocalRing.closedPoint ℂ) ∈ Y.basicOpen a ↔
      (ΓSpecIso C).hom (q.appTop a) ≠ 0 := by
  change IsLocalRing.closedPoint ℂ ∈ q ⁻¹ᵁ Y.basicOpen a ↔ _
  rw [Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine']
  let z : ℂ := (ΓSpecIso C).hom (q.appTop a)
  change IsLocalRing.closedPoint ℂ ∈ PrimeSpectrum.basicOpen z ↔ z ≠ 0
  rw [PrimeSpectrum.mem_basicOpen]
  change (ΓSpecIso C).hom (q.appTop a) ∉ IsLocalRing.maximalIdeal ℂ ↔ _
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]

/-- The real point viewed as a point of the actual complexification. -/
def complexifiedRealPointValue (X : Over (Spec R)) (p : specOver ℝ ℝ ⟶ X) :
    ((Over.pullback bRC).obj X).left :=
  (pointOfComplexification X (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ p)).left
    (IsLocalRing.closedPoint ℂ)

/-- A family of real points that separates the real regular functions is
Zariski dense after passage to the actual complexification. -/
theorem denseRange_complexifiedRealPointValue
    (X : Over (Spec R)) [IsAffine X.left] {J : Type*}
    (p : J → (specOver ℝ ℝ ⟶ X))
    (hsep : ∀ a : Γ(X.left, ⊤), (∀ j, (ΓSpecIso R).hom ((p j).left.appTop a) = 0) → a = 0) :
    DenseRange (fun j ↦ complexifiedRealPointValue X (p j)) := by
  let Y := ((Over.pullback bRC).obj X).left
  let : IsAffineHom X.hom := isAffineHom_of_isAffine X.hom
  let : IsAffine Y := inferInstanceAs (IsAffine (pullback X.hom bRC))
  let H := isBasis_basicOpen Y
  apply TopologicalSpace.IsTopologicalBasis.dense_iff H |>.mpr
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩ hne
  by_contra hdisj
  have hzero (j : J) : (ΓSpecIso C).hom ((pointOfComplexification X
      (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ p j)).left.appTop a) = 0 := by
    by_contra hn
    exact hdisj ⟨complexifiedRealPointValue X (p j),
      (complexPoint_mem_basicOpen _ _).mpr hn, ⟨j, rfl⟩⟩
  obtain ⟨r, s, hvan, he⟩ := exists_eval_complexified_point_decomposition X a
  have hsums (j : J) := (he (p j)).symm.trans (hzero j)
  have hr : r = 0 := hsep r fun j ↦ by
    simpa [Complex.mul_re] using congrArg Complex.re (hsums j)
  have hs : s = 0 := hsep s fun j ↦ by
    simpa [Complex.mul_im] using congrArg Complex.im (hsums j)
  rw [hvan hr hs, Scheme.basicOpen_zero] at hne
  exact Set.not_nonempty_empty hne

/-- Continuity of all real regular evaluations gives continuity of the
corresponding point map into the Zariski topology of the complexification. -/
theorem continuous_complexifiedRealPointValue
    (X : Over (Spec R)) [IsAffine X.left] {J : Type*} [TopologicalSpace J]
    (p : J → (specOver ℝ ℝ ⟶ X))
    (hp : ∀ a : Γ(X.left, ⊤), Continuous (fun j ↦ (ΓSpecIso R).hom ((p j).left.appTop a))) :
    Continuous (fun j ↦ complexifiedRealPointValue X (p j)) := by
  let Y := ((Over.pullback bRC).obj X).left
  let : IsAffineHom X.hom := isAffineHom_of_isAffine X.hom
  let : IsAffine Y := inferInstanceAs (IsAffine (pullback X.hom bRC))
  let H := isBasis_basicOpen Y
  apply TopologicalSpace.IsTopologicalBasis.continuous_iff H |>.mpr
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  obtain ⟨r, s, _, he⟩ := exists_eval_complexified_point_decomposition X a
  have hpre : (fun j ↦ complexifiedRealPointValue X (p j)) ⁻¹' (Y.basicOpen a : Set Y) =
      {j | ((ΓSpecIso R).hom ((p j).left.appTop r) : ℂ) +
            Complex.I * ((ΓSpecIso R).hom ((p j).left.appTop s) : ℂ) ≠ 0} := by
    ext j
    exact (complexPoint_mem_basicOpen _ _).trans
      (Iff.of_eq (congrArg (fun v : ℂ ↦ v ≠ 0) (he (p j))))
  rw [hpre]
  exact isOpen_ne_fun ((Complex.continuous_ofReal.comp (hp r)).add
    (continuous_const.mul (Complex.continuous_ofReal.comp (hp s)))) continuous_const

set_option backward.isDefEq.respectTransparency false in
/-- A family separating the real regular functions separates the regular
functions on the actual affine complexification. -/
private theorem regular_eq_zero_of_eval_complexified_points
    (X : Over (Spec R)) [IsAffine X.left] {J : Type*}
    (p : J → (specOver ℝ ℝ ⟶ X))
    (hsep : ∀ a : Γ(X.left, ⊤),
      (∀ j, (ΓSpecIso R).hom ((p j).left.appTop a) = 0) → a = 0)
    (a : Γ(((Over.pullback bRC).obj X).left, ⊤))
    (ha : ∀ j, (ΓSpecIso C).hom ((pointOfComplexification X
      (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ p j)).left.appTop a) = 0) : a = 0 := by
  obtain ⟨r, s, hvan, he⟩ := exists_eval_complexified_point_decomposition X a
  have hx (j : J) := (he (p j)).symm.trans (ha j)
  exact hvan
    (hsep r fun j ↦ by simpa [Complex.mul_re] using congrArg Complex.re (hx j))
    (hsep s fun j ↦ by simpa [Complex.mul_im] using congrArg Complex.im (hx j))

set_option backward.isDefEq.respectTransparency false in
private theorem baseChangeSubgroupIso_inv_comp_arrow
    (G : Grp (Over (Spec R))) (P : Subobject G) :
    (baseChangeSubgroupIso bRC G P).inv ≫ (baseChangeSubgroup bRC G P).arrow =
      ((Over.pullback bRC).mapGrp).map P.arrow := by
  let : Mono P.arrow.hom.hom := inferInstanceAs (Mono ((Grp.forget _).map P.arrow))
  let : Mono ((Over.pullback bRC).map P.arrow.hom.hom) := inferInstance
  let : Mono (((Over.pullback bRC).mapGrp).map P.arrow) :=
    (Grp.forget _).mono_of_mono_map
      (inferInstanceAs (Mono ((Over.pullback bRC).map P.arrow.hom.hom)))
  unfold baseChangeSubgroupIso baseChangeSubgroup
  exact Subobject.underlyingIso_arrow _

/-- The square of an original real torus point, viewed in the actual
complexification of that subgroup. -/
def squarePointOfComplexifiedTorus (G : Grp (Over (Spec R))) (P : Subobject G)
    (p : specOver ℝ ℝ ⟶ (P : Grp (Over (Spec R))).X) :
    specOver ℂ ℂ ⟶ (baseChangeSubgroup bRC G P : Grp (Over (Spec C))).X :=
  pointOfComplexification (P : Grp (Over (Spec R))).X
    (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ (p ^ 2)) ≫
      (baseChangeSubgroupIso bRC G P).inv.hom.hom

set_option backward.isDefEq.respectTransparency false in
theorem squarePointOfComplexifiedTorus_comp_arrow
    (G : Grp (Over (Spec R))) (P : Subobject G)
    (p : specOver ℝ ℝ ⟶ (P : Grp (Over (Spec R))).X) :
    squarePointOfComplexifiedTorus G P p ≫ (baseChangeSubgroup bRC G P).arrow.hom.hom =
      pointOfComplexification G.X
        (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ (p ^ 2) ≫ P.arrow.hom.hom) := by
  rw [squarePointOfComplexifiedTorus, Category.assoc, ← Grp.comp_hom_hom,
    baseChangeSubgroupIso_inv_comp_arrow]
  exact pointOfComplexification_natural P.arrow.hom.hom _

set_option backward.isDefEq.respectTransparency false in
/-- The square real points of the original split torus separate regular
functions on its actual base-changed subgroup.

Blueprint: unitary_shimura.algebraic_cartan_lie_comparison
-/
theorem regular_eq_zero_of_eval_complexified_squareRealPoints
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] (P : Subobject G)
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
    (a : Γ((baseChangeSubgroup bRC G P : Grp (Over (Spec C))).X.left, ⊤))
    (ha : ∀ p, (ΓSpecIso C).hom ((squarePointOfComplexifiedTorus G P p).left.appTop a) = 0) :
    a = 0 := by
  let T : Grp (Over (Spec R)) := P
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let e := (((Grp.forget (Over (Spec C))) ⋙ (Over.forget (Spec C))).mapIso
    (baseChangeSubgroupIso bRC G P).symm).hom
  let : IsIso e.appTop := inferInstanceAs (IsIso (Scheme.Γ.map e.op))
  apply (ConcreteCategory.bijective_of_isIso e.appTop).1
  rw [map_zero]
  apply regular_eq_zero_of_eval_complexified_points T.X (fun p : specOver ℝ ℝ ⟶ T.X ↦ p ^ 2)
  · exact regular_eq_zero_of_eval_squareRealPoints T hT
  · intro p
    have hp := ha p
    rw [squarePointOfComplexifiedTorus, Over.comp_left, Scheme.Hom.comp_appTop] at hp
    exact hp

set_option backward.isDefEq.respectTransparency false in
/-- A real point in the complexified subgroup lies in the original real
subgroup. -/
private theorem mem_realPoints_of_mem_complexified
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] (P : Subobject G)
    (hP : IsClosedSubgroupScheme G P) (p : specOver ℝ ℝ ⟶ G.X)
    (hp : pointOfComplexification G.X (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ p) ∈
      subgroupSchemePoints _ (baseChangeSubgroup bRC G P) (specOver ℂ ℂ)) :
    p ∈ subgroupSchemePoints G P (specOver ℝ ℝ) := by
  let T : Grp (Over (Spec R)) := P
  let i := P.arrow.hom.hom
  let Q := baseChangeSubgroup bRC G P
  let e := baseChangeSubgroupIso bRC G P
  obtain ⟨q, hq⟩ := (mem_subgroupSchemePoints_iff _ Q _ _).mp hp
  let qc := q ≫ e.hom.hom.hom
  have hq' : qc ≫ (Over.pullback bRC).map i =
      pointOfComplexification G.X (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ p) := by
    have he : e.hom ≫ ((Over.pullback bRC).mapGrp).map P.arrow = Q.arrow := by
      rw [← baseChangeSubgroupIso_inv_comp_arrow G P, Iso.hom_inv_id_assoc]
    change q ≫ e.hom.hom.hom ≫ (((Over.pullback bRC).mapGrp).map P.arrow).hom.hom = _
    rw [← Grp.comp_hom_hom, he]
    exact hq
  have hw : (qc.left ≫ pullback.fst T.X.hom bRC) ≫ T.X.hom = (specOver ℝ ℂ).hom := by
    have hqc : qc.left ≫ pullback.snd T.X.hom bRC = 𝟙 _ := qc.w.trans (specOver_self_hom ℂ)
    rw [Category.assoc, pullback.condition, ← Category.assoc, hqc, Category.id_comp]
    rfl
  let z : specOver ℝ ℂ ⟶ T.X := Over.homMk (qc.left ≫ pullback.fst T.X.hom bRC) hw
  have hz : z ≫ i = specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ p := by
    apply Over.OverMorphism.ext
    have h := congrArg (fun v : specOver ℂ ℂ ⟶ (Over.pullback bRC).obj G.X ↦
      v.left ≫ pullback.fst G.X.hom bRC) hq'
    rw [pointOfComplexification_fst] at h
    simp only [Over.comp_left, Category.assoc, Over.pullback_map_left, pullback.lift_fst] at h
    exact h
  let : G.X.left.Over (Spec R) := ⟨G.X.hom⟩
  let : GrpObj (G.X.left.asOver (Spec R)) := G.grp
  let : T.X.left.Over (Spec R) := ⟨T.X.hom⟩
  let : GrpObj (T.X.left.asOver (Spec R)) := T.grp
  let : IsClosedImmersion i.left := hP
  apply (mem_subgroupSchemePoints_iff G P _ p).mpr
  apply (realPoints_mem_range_iff_vanish i p).mpr
  intro a ha
  have heval : (ΓSpecIso C).hom
        ((specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ p).left.appTop a) =
      (realPointsEvaluation G.X.left p a : ℂ) := by
    change ((bRC ≫ p.left).appTop ≫ (ΓSpecIso C).hom) a =
      (p.left.appTop ≫ (ΓSpecIso R).hom ≫ iRC) a
    rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality]
  have hz0 : (realPointsEvaluation G.X.left p a : ℂ) = 0 := by
    rw [← heval, ← hz, Over.comp_left, Scheme.Hom.comp_appTop]
    let z0 : Spec C ⟶ T.X.left := z.left
    let ev : Γ(T.X.left, ⊤) →+* ℂ := (z0.appTop ≫ (ΓSpecIso C).hom).hom
    change ev (i.left.appTop a) = 0
    exact (congrArg ev ha).trans (map_zero ev)
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_zero] using hz0)

local instance : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

set_option backward.isDefEq.respectTransparency false in
/-- If the complexification of a real family is a family of diagonal
exponentials containing the squares of all original real torus points,
then the real family lies in the original geometrically maximal torus.

Blueprint: unitary_shimura.algebraic_cartan_lie_comparison
-/
theorem mem_realTorus_of_diagonalExponential
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] (P : Subobject G)
    (hP : IsGeometricMaximalTorus ℝ ℂ G P) (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
    {n : ℕ} (i : ((Over.pullback bRC).mapGrp).obj G ⟶ GeneralLinear.groupScheme ℂ n)
    [IsClosedImmersion i.hom.hom.left]
    {E : Type} [AddCommGroup E] [Module ℝ E]
    (w : Fin n → (E →ₗ[ℝ] ℂ)) (g : E → (specOver ℝ ℝ ⟶ G.X))
    (hg : ∀ v, (GeneralLinear.schemePointsMulEquiv n ℂ
        (pointOfComplexification G.X (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ g v) ≫ i.hom.hom) :
        Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal (fun a ↦ Complex.exp (w a v)))
    (hsq : ∀ p : specOver ℝ ℝ ⟶ (P : Grp (Over (Spec R))).X,
      ∃ u : E, (p ^ 2) ≫ P.arrow.hom.hom = g u) (v : E) :
    g v ∈ subgroupSchemePoints G P (specOver ℝ ℝ) := by
  apply mem_realPoints_of_mem_complexified G P hP.1
  refine mem_maximalTorus_of_diagonalExponential _ i _ hP.2 w
    (fun u ↦ pointOfComplexification G.X (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ g u)) hg
    (squarePointOfComplexifiedTorus G P) (regular_eq_zero_of_eval_complexified_squareRealPoints G P hP.1 hT)
    (fun p ↦ ?_) v
  obtain ⟨u, hu⟩ := hsq p
  exact ⟨u, by rw [squarePointOfComplexifiedTorus_comp_arrow, hu]⟩

attribute [local instance] lieInclusion_kernelTopology

set_option backward.isDefEq.respectTransparency false in
/-- Inclusion of original subgroup schemes is preserved by their actual
complexification.

Blueprint: unitary_shimura.borel_cartan_comparison
-/
theorem baseChangeSubgroup_complex_mono
    (G : Grp (Over (Spec R))) (P Q : Subobject G) (h : P ≤ Q) :
    baseChangeSubgroup bRC G P ≤ baseChangeSubgroup bRC G Q := by
  let F := (Over.pullback bRC).mapGrp
  let eP := baseChangeSubgroupIso bRC G P
  let eQ := baseChangeSubgroupIso bRC G Q
  apply Subobject.le_of_comm (eP.hom ≫ F.map (Subobject.ofLE P Q h) ≫ eQ.inv)
  calc
    _ = eP.hom ≫ F.map (Subobject.ofLE P Q h) ≫ F.map Q.arrow := by
      rw [Category.assoc, Category.assoc, baseChangeSubgroupIso_inv_comp_arrow]
    _ = eP.hom ≫ F.map P.arrow := by
      rw [← F.map_comp, Subobject.ofLE_arrow]
    _ = _ := by rw [← baseChangeSubgroupIso_inv_comp_arrow G P, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Inclusion of the actual complexifications implies inclusion of the
original real subgroup schemes when the source is smooth geometrically
connected and the target is closed.

Blueprint: unitary_shimura.borel_cartan_comparison
-/
theorem subgroupScheme_le_of_complexification_le
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] (P Q : Subobject G)
    (hQ : IsClosedSubgroupScheme G Q)
    [IsAffine (P : Grp (Over (Spec R))).X.left]
    [Smooth (P : Grp (Over (Spec R))).X.hom]
    [GeometricallyConnected (P : Grp (Over (Spec R))).X.hom]
    (h : baseChangeSubgroup bRC G P ≤ baseChangeSubgroup bRC G Q) : P ≤ Q := by
  apply subgroupScheme_le_of_open_realPoints_subset P Q hQ isOpen_univ ⟨1, Set.mem_univ _⟩
  intro x _
  apply mem_realPoints_of_mem_complexified G Q hQ (x ≫ P.arrow.hom.hom)
  apply (subgroupSchemePoints_mono _ h (specOver ℂ ℂ))
  apply (mem_subgroupSchemePoints_iff _ _ _ _).mpr
  refine ⟨pointOfComplexification (P : Grp (Over (Spec R))).X
    (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ x) ≫
      (baseChangeSubgroupIso bRC G P).inv.hom.hom, ?_⟩
  rw [Category.assoc, ← Grp.comp_hom_hom, baseChangeSubgroupIso_inv_comp_arrow]
  exact pointOfComplexification_natural P.arrow.hom.hom _

end Langlands.RealCoveringGroups
