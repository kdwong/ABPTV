import LanglandsLean.RepresentationTheory.RealCoveringGroups.UnipotentMatrixRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationAlgebraPoints
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Homomorphisms with smooth unipotent source and zero differential

The home entry is `unitary_shimura.cocharacter_conjugation`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

private theorem exists_augmented_dualNumber_linear_image
    {A B D : Type*} [CommRing A] [CommRing B] [CommRing D]
    [Algebra ℝ A] [Algebra ℝ B] [Algebra ℝ D] (e : A →ₐ[ℝ] ℝ)
    (s : B →ₗ[ℝ] D) (y : A →ₐ[ℝ] DualNumber B)
    (hy : ∀ x, (y x).fst = algebraMap ℝ B (e x)) :
    ∃ z : A →ₐ[ℝ] DualNumber D,
      (∀ x, (z x).fst = algebraMap ℝ D (e x)) ∧ (∀ x, (z x).snd = s (y x).snd) := by
  have hsmul (r : ℝ) (x : B) : s (algebraMap ℝ B r * x) = algebraMap ℝ D r * s x := by
    simp only [← Algebra.smul_def, map_smul]
  let z : A →ₐ[ℝ] DualNumber D := {
    toFun := fun x ↦ ⟨algebraMap ℝ D (e x), s (y x).snd⟩
    map_one' := by apply TrivSqZeroExt.ext <;> simp
    map_zero' := by apply TrivSqZeroExt.ext <;> simp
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
  exact ⟨z, fun x ↦ rfl, fun x ↦ rfl⟩

private theorem augmented_dualNumber_snd_eq_zero_of_forall_real {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℝ A] [Algebra ℝ B] (e : A →ₐ[ℝ] ℝ) (y : A →ₐ[ℝ] DualNumber B)
    (hy : ∀ x, (y x).fst = algebraMap ℝ B (e x)) (b : A)
    (h : ∀ z : A →ₐ[ℝ] DualNumber ℝ, (∀ x, (z x).fst = e x) → (z b).snd = 0) :
    (y b).snd = 0 := by
  by_contra hb
  obtain ⟨s, hs⟩ := Module.Projective.exists_dual_ne_zero ℝ hb
  obtain ⟨z, hfst, hsnd⟩ := exists_augmented_dualNumber_linear_image e s y hy
  exact hs ((hsnd b).symm.trans (h z (fun x ↦ by simpa only [Algebra.algebraMap_self_apply] using hfst x)))

open _root_.AlgebraicGeometry CategoryTheory _root_.AlgebraicGeometry.Scheme TauCeti
open Langlands.AlgebraicGeometry
open scoped ContDiff Manifold CategoryTheory.MonObj

local notation "S" => Spec (CommRingCat.of ℝ)
local notation "Chart" X:arg => 𝓘(ℝ, Fin (realPointsDimension X) → ℝ)

local instance tangentTopology (X : Scheme) [X.Over S] [GrpObj (X.asOver S)] :
    TopologicalSpace (points ℝ X ℝ) := realPointsTopology X
local instance tangentChart (X : Scheme) [X.Over S]
    [GrpObj (X.asOver S)] [IsAffine X] [Smooth (X ↘ S)] :
    ChartedSpace (Fin (realPointsDimension X) → ℝ) (points ℝ X ℝ) := realPointsChartedSpace X

local instance tangentGammaAlgebra (X : Scheme) [X.Over S] : Algebra ℝ Γ(X, ⊤) :=
  AlgHomPointsPresheaf.gammaAlgebra (.of ℝ) (X.asOver S)

private theorem pointAlgHom_one_base {X : Scheme} [X.Over S] [GrpObj (X.asOver S)]
    (B : Type) [CommRing B] [Algebra ℝ B] (b : Γ(X, ⊤)) :
    pointAlgHom X (1 : points ℝ X B) b =
      algebraMap ℝ B (pointAlgHom X (1 : points ℝ X ℝ) b) := by
  have h : points.map ℝ X (Algebra.ofId ℝ B) (1 : points ℝ X ℝ) = 1 :=
    MonObj.comp_one (specOverHom ℝ (Algebra.ofId ℝ B))
  calc
    _ = pointAlgHom X (points.map ℝ X (Algebra.ofId ℝ B) (1 : points ℝ X ℝ)) b :=
      congrArg (fun p : points ℝ X B ↦ pointAlgHom X p b) h.symm
    _ = _ := AlgHom.congr_fun (pointAlgHom_points_map X (Algebra.ofId ℝ B) 1) b

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- A smooth algebraic group homomorphism with zero real differential
takes every tangent point at the identity over a real algebra to the identity.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem tangentPoint_eq_one_of_zero_realDifferential
    {H G : Scheme} [H.Over S] [GrpObj (H.asOver S)] [IsAffine H] [Smooth (H ↘ S)]
    [G.Over S] [GrpObj (G.asOver S)] [IsAffine G] [Smooth (G ↘ S)]
    (f : H ⟶ G) [f.IsOver S] [IsMonHom (f.asOver S)]
    (hf : mfderiv (Chart H) (Chart G) (realPointsMap f) (1 : points ℝ H ℝ) = 0)
    (B : Type) [CommRing B] [Algebra ℝ B]
    (y : points ℝ H (DualNumber B))
    (hy : points.map ℝ H (TrivSqZeroExt.fstHom ℝ B B) y = 1) :
    y ≫ f.asOver S = 1 := by
  let e := pointAlgHom H (1 : points ℝ H ℝ)
  let yAlg := pointAlgHom H y
  have hyAlg (b : Γ(H, ⊤)) : (yAlg b).fst = algebraMap ℝ B (e b) := by
    have h := pointAlgHom_points_map H (TrivSqZeroExt.fstHom ℝ B B) y
    rw [hy] at h
    exact (AlgHom.congr_fun h b).symm.trans (pointAlgHom_one_base B b)
  apply (pointAlgHomEquiv (R := DualNumber B) G).injective
  apply AlgHom.ext
  intro a
  change pointAlgHom G (y ≫ f.asOver S) a =
    pointAlgHom G (1 : points ℝ G (DualNumber B)) a
  rw [pointAlgHom_postcomp, pointAlgHom_one_base]
  apply TrivSqZeroExt.ext
  · change (yAlg (f.appTop a)).fst = algebraMap ℝ B (pointAlgHom G (1 : points ℝ G ℝ) a)
    rw [hyAlg]
    change algebraMap ℝ B (pointAlgHom H (1 : points ℝ H ℝ) ((f.asOver S).left.appTop a)) = _
    rw [← pointAlgHom_postcomp H (1 : points ℝ H ℝ) (f.asOver S) a, MonObj.one_comp]
  · change (yAlg (f.appTop a)).snd = 0
    apply augmented_dualNumber_snd_eq_zero_of_forall_real e yAlg hyAlg
    intro z hz
    let p := (pointAlgHomEquiv (R := DualNumber ℝ) H).symm z
    have hp : pointAlgHom H p = z := (pointAlgHomEquiv (R := DualNumber ℝ) H).apply_symm_apply _
    have hp₀ : points.map ℝ H (TrivSqZeroExt.fstHom ℝ ℝ ℝ) p = 1 := by
      apply (pointAlgHomEquiv (R := ℝ) H).injective
      change pointAlgHom H (points.map ℝ H (TrivSqZeroExt.fstHom ℝ ℝ ℝ) p) = e
      rw [pointAlgHom_points_map, hp]
      exact AlgHom.ext hz
    obtain ⟨v, hv⟩ := surjective_realPointTangent_one H ⟨p, hp₀⟩
    have he : (realPointTangent H (1 : points ℝ H ℝ) v).val = p := congrArg Subtype.val hv
    have hv' := congrArg TrivSqZeroExt.snd (pointAlgHom_realTangent_coordinates H v (f.appTop a))
    rw [he, hp, ← realPointTangentLieEquiv_apply] at hv'
    rw [hv', ← realPointTangentLieEquiv_natural H f v a, hf]
    simp

private def powerEval {B : Type} [CommRing B] [Algebra ℝ B] (t : B) :
    Polynomial B →ₐ[ℝ] B := (Polynomial.aeval t : Polynomial B →ₐ[B] B).restrictScalars ℝ

private def infinitesimalEval (B : Type) [CommRing B] [Algebra ℝ B] :
    Polynomial B →ₐ[ℝ] DualNumber B :=
  (Polynomial.aeval (DualNumber.eps : DualNumber B) :
    Polynomial B →ₐ[B] DualNumber B).restrictScalars ℝ

private theorem fst_comp_infinitesimalEval (B : Type) [CommRing B] [Algebra ℝ B] :
    (TrivSqZeroExt.fstHom ℝ B B).comp (infinitesimalEval B) = powerEval (0 : B) := by
  apply Polynomial.algHom_ext'
  · apply AlgHom.ext
    intro b
    change (infinitesimalEval B (Polynomial.C b)).fst = powerEval (0 : B) (Polynomial.C b)
    simp [infinitesimalEval, powerEval, TrivSqZeroExt.algebraMap_eq_inl]
  · change (infinitesimalEval B Polynomial.X).fst = powerEval (0 : B) Polynomial.X
    simp [infinitesimalEval, powerEval]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- A homomorphism from a smooth unipotent affine real algebraic group
to a smooth affine real algebraic group is trivial if its differential
on real points vanishes at the identity.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem unipotent_morphism_eq_zero_of_zero_realDifferential
    {H G : Scheme} [H.Over S] [IsAlgebraicGroup H S] [IsAffine H] [Smooth (H ↘ S)]
    [G.Over S] [IsAlgebraicGroup G S] [IsAffine G] [Smooth (G ↘ S)]
    (hH : Langlands.ReductiveGroups.IsUnipotentAlgebraicGroup ℝ H)
    (f : H ⟶ G) [f.IsOver S] [IsMonHom (f.asOver S)]
    (hf : mfderiv (Chart H) (Chart G) (realPointsMap f) (1 : points ℝ H ℝ) = 0) :
    (Grp.homMk (f.asOver S) : Grp.mk (H.asOver S) ⟶ Grp.mk (G.asOver S)) = 0 := by
  let H' := Grp.mk (H.asOver S)
  let G' := Grp.mk (G.asOver S)
  obtain ⟨n, j, hj⟩ := exists_closedImmersion_generalLinear (k := ℝ) H
  obtain ⟨m, k, hk⟩ := exists_closedImmersion_generalLinear (k := ℝ) G
  let : IsClosedImmersion j.hom.hom.left := hj
  let : IsClosedImmersion k.hom.hom.left := hk
  let : IsAffine (Grp.mk (G.asOver S)).X.left := ‹IsAffine G›
  have hpoint (B : Type) [CommRing B] [Algebra ℝ B] (x : points ℝ H B) :
      x ≫ f.asOver S = 1 := by
    have hn := isNilpotent_generalLinear_matrix_sub_one_of_unipotent H hH j B x
    obtain ⟨u, hu⟩ := exists_polynomialPowers_of_unipotentPoint j B x hn
    let y := specOverHom ℝ (infinitesimalEval B) ≫ u
    have hy : points.map ℝ H (TrivSqZeroExt.fstHom ℝ B B) y = 1 := by
      change specOverHom ℝ (TrivSqZeroExt.fstHom ℝ B B) ≫
        specOverHom ℝ (infinitesimalEval B) ≫ u = 1
      have he : specOverHom ℝ (TrivSqZeroExt.fstHom ℝ B B) ≫
          specOverHom ℝ (infinitesimalEval B) = specOverHom ℝ (powerEval (0 : B)) := by
        rw [← fst_comp_infinitesimalEval]
        apply Over.OverMorphism.ext
        change Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℝ B B).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (infinitesimalEval B).toRingHom) = _
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        rfl
      rw [← Category.assoc, he]
      have h0 : specOverHom ℝ (powerEval ((0 : ℕ) : B)) ≫ u = x ^ (0 : ℕ) := hu 0
      simpa only [Nat.cast_zero, pow_zero] using h0
    have hfy := tangentPoint_eq_one_of_zero_realDifferential f hf B y hy
    let q : points ℝ H B →* points ℝ G B :=
      ((yonedaGrp.map (Grp.homMk (f.asOver S) : H' ⟶ G')).app (Opposite.op (specOver ℝ B))).hom
    let v := u ≫ f.asOver S
    have hv (r : ℕ) : specOverHom ℝ (powerEval (r : B)) ≫ v = q x ^ r := by
      change specOverHom ℝ (powerEval (r : B)) ≫ u ≫ f.asOver S = q x ^ r
      rw [← Category.assoc, show specOverHom ℝ (powerEval (r : B)) ≫ u = x ^ r from hu r, ← map_pow]
      rfl
    have hv₀ : specOverHom ℝ (infinitesimalEval B) ≫ v = 1 := by
      change specOverHom ℝ (infinitesimalEval B) ≫ u ≫ f.asOver S = 1
      rw [← Category.assoc]
      exact hfy
    have hmat (i l : Fin m) :
        (generalLinearPointHom G m (DualNumber B) k 1) i l =
          ⟨(1 : Matrix (Fin m) (Fin m) B) i l, (0 : Matrix (Fin m) (Fin m) B) i l⟩ := by
      rw [map_one, Units.val_one]
      apply TrivSqZeroExt.ext <;> by_cases h : i = l <;> simp [Matrix.one_apply, h]
    obtain ⟨z, _, hz⟩ := existsUnique_point_of_nilpotentTangent k B 1 0 0
      (by simp) hmat
    have hxz : q x = z := hz _ ⟨v, hv, hv₀⟩
    have h1z : (1 : points ℝ G B) = z := hz _ ⟨1, fun r ↦ by simp [MonObj.comp_one],
      MonObj.comp_one _⟩
    exact hxz.trans h1z.symm
  let B := Γ(H, ⊤)
  let : Algebra ℝ B := AlgHomPointsPresheaf.gammaAlgebra (.of ℝ) (H.asOver S)
  let x := (pointAlgHomEquiv (R := B) H).symm (AlgHom.id ℝ B)
  have hx : pointAlgHom H x = AlgHom.id ℝ B := (pointAlgHomEquiv (R := B) H).apply_symm_apply _
  have h := hpoint B x
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  apply _root_.AlgebraicGeometry.ext_of_isAffine
  ext a
  change f.appTop a = (0 : H' ⟶ G').hom.hom.left.appTop a
  have he : x ≫ (0 : H' ⟶ G').hom.hom = 1 := MonObj.comp_one _
  have hh := congrArg (fun p : points ℝ G B ↦ pointAlgHom G p a) (h.trans he.symm)
  rw [pointAlgHom_postcomp, pointAlgHom_postcomp, hx] at hh
  exact hh

end Langlands.RealCoveringGroups
