import LanglandsLean.AlgebraicGeometry.AlgebraicSubgroup
import LanglandsLean.AlgebraicGeometry.AlgHomPointsPresheaf
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Smoothness of the original algebraic fixed subgroup

The coordinate algebra of the existing equalizer of an involution and
the identity is the quotient by the ideal of differences. Its lifting
property over square-zero ideals follows by averaging two lifts. The
argument applies over the real field and uses no real-point manifold.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite
open CategoryTheory.Limits
open Langlands.AlgebraicGeometry.AlgHomPointsPresheaf

namespace Langlands.AlgebraicGeometry

private theorem formallySmooth_involution_quotient
    {A : Type*} [CommRing A] [Algebra ℝ A] [Algebra.FormallySmooth ℝ A]
    (σ : A →ₐ[ℝ] A) (hσ : Function.Involutive σ) :
    Algebra.FormallySmooth ℝ (A ⧸ Ideal.span (Set.range fun x ↦ σ x - x)) := by
  let J : Ideal A := Ideal.span (Set.range fun x ↦ σ x - x)
  let q : A →ₐ[ℝ] A ⧸ J := Ideal.Quotient.mkₐ ℝ J
  have hq (x : A) : q (σ x) = q x := by
    rw [← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self x))
  apply Algebra.FormallySmooth.iff_comp_surjective.mpr
  intro B _ _ I hI f
  let b := Ideal.Quotient.mkₐ ℝ I
  obtain ⟨l, hl⟩ := Algebra.FormallySmooth.comp_surjective ℝ A I hI (f.comp q)
  have hmod (x : A) : b (l x) = f (q x) := DFunLike.congr_fun hl x
  have hmem (x : A) : l (σ x) - l x ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change b (l (σ x) - l x) = 0
    rw [map_sub, hmod, hmod, hq, sub_self]
  have hzero (x y : A) : (l (σ x) - l x) * (l (σ y) - l y) = 0 := by
    have h := Ideal.mul_mem_mul (hmem x) (hmem y)
    rwa [← pow_two, hI, Ideal.mem_bot] at h
  let r := algebraMap ℝ B (1 / 2)
  have hr : r + r = 1 := by
    change algebraMap ℝ B (1 / 2) + algebraMap ℝ B (1 / 2) = 1
    rw [← map_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, map_one]
  let u : A →ₐ[ℝ] B :=
    { toFun := fun x ↦ r * (l x + l (σ x))
      map_zero' := by simp
      map_one' := by simp only [map_one, mul_add, mul_one, hr]
      map_add' := fun x y ↦ by simp only [map_add]; ring
      map_mul' := fun x y ↦ by
        simp only [map_mul]
        linear_combination r ^ 2 * hzero x y - r * (l x * l y + l (σ x) * l (σ y)) * hr
      commutes' := fun c ↦ by
        simp only [AlgHom.commutes, mul_add, ← add_mul, hr, one_mul] }
  have huinv (x : A) : u (σ x) = u x := by
    change r * (l (σ x) + l (σ (σ x))) = r * (l x + l (σ x))
    rw [hσ, add_comm]
  have hu0 : J ≤ RingHom.ker u.toRingHom := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    change u (σ x - x) = 0
    rw [map_sub, huinv, sub_self]
  refine ⟨Ideal.Quotient.liftₐ J u hu0, ?_⟩
  apply Ideal.Quotient.algHom_ext ℝ
  ext x
  change b (r * (l x + l (σ x))) = f (q x)
  have hb : b r + b r = 1 := by
    simpa only [map_add, map_one] using congrArg b hr
  rw [map_mul, map_add, hmod, hmod, hq, mul_add, ← add_mul, hb, one_mul]

local notation "RR" => CommRingCat.of ℝ

private theorem smooth_over_affine_iff (X : Over (Spec RR)) [IsAffine X.left] :
    letI := gammaAlgebra RR X
    Smooth X.hom ↔ Algebra.Smooth ℝ Γ(X.left, ⊤) := by
  let := gammaAlgebra RR X
  rw [HasRingHomProperty.iff_of_isAffine (P := @Smooth), ← RingHom.smooth_algebraMap]
  let e := (Scheme.ΓSpecIso RR).commRingCatIsoToRingEquiv
  change X.hom.appTop.hom.Smooth ↔ (X.hom.appTop.hom.comp e.symm.toRingHom).Smooth
  constructor
  · exact fun h ↦ (RingHom.Smooth.of_bijective e.symm.bijective).comp h
  · intro h
    have hh := (RingHom.Smooth.of_bijective e.bijective).comp h
    convert hh using 1
    ext x
    change X.hom.appTop.hom x = X.hom.appTop.hom (e.symm (e x))
    rw [e.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The original algebraic equalizer of an involution and the identity on a
smooth affine real group scheme is smooth over the real field.

Blueprint: affine_group_schemes.closed_normal_subgroups
-/
theorem smooth_equalizerSubobject_of_involutive
    (G : Grp (Over (Spec RR))) [IsAffine G.X.left]
    [Smooth G.X.hom] (θ : G ⟶ G) (hθ : θ ≫ θ = 𝟙 G) :
    Smooth (equalizerSubobject θ (𝟙 G) : Grp (Over (Spec RR))).X.hom := by
  let P := equalizerSubobject θ (𝟙 G)
  let K : Grp (Over (Spec RR)) := P
  let i : K.X ⟶ G.X := P.arrow.hom.hom
  let : IsClosedImmersion i.left := isClosedSubgroupScheme_equalizer G θ (𝟙 G)
  obtain ⟨hK, hi⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine
    (X := K.X.left) (Y := G.X.left) i.left
  let : IsAffine K.X.left := hK
  let A := Γ(G.X.left, ⊤)
  let C := Γ(K.X.left, ⊤)
  let : Algebra ℝ A := gammaAlgebra RR G.X
  let : Algebra ℝ C := gammaAlgebra RR K.X
  let σ : A →ₐ[ℝ] A := gammaAlgHom RR θ.hom.hom
  let r : A →ₐ[ℝ] C := gammaAlgHom RR i
  have hsigma : Function.Involutive σ := by
    intro x
    have h := congrArg (fun f : G ⟶ G ↦ f.hom.hom.left.appTop.hom x) hθ
    change θ.hom.hom.left.appTop.hom (θ.hom.hom.left.appTop.hom x) = x
    simpa only [Grp.comp_hom_hom, Over.comp_left, Scheme.Hom.comp_appTop, Grp.id_hom_hom,
      Over.id_left, Scheme.Hom.id_appTop, CommRingCat.comp_apply, CommRingCat.id_apply] using h
  let J : Ideal A := Ideal.span (Set.range fun x ↦ σ x - x)
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ G.X.left.isoSpec.inv
  let Y := Over.mk (q ≫ G.X.hom)
  let y : Y ⟶ G.X := Over.homMk q rfl
  have hqcomp : q ≫ G.X.left.toSpecΓ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) := by
    change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ G.X.left.isoSpec.inv) ≫
      G.X.left.isoSpec.hom = _
    simp
  let e := Scheme.ΓSpecIso (.of (A ⧸ J))
  have hq : q.appTop ≫ e.hom = CommRingCat.ofHom (Ideal.Quotient.mk J) := by
    have h := congrArg (fun f ↦ f.appTop ≫ e.hom) hqcomp
    simp only [Scheme.Hom.comp_appTop, Category.assoc, e, Scheme.ΓSpecIso_naturality,
      Scheme.toSpecΓ_appTop] at h
    exact (cancel_epi (Scheme.ΓSpecIso Γ(G.X.left, ⊤)).hom).mp h
  have hy : y ≫ θ.hom.hom = y ≫ 𝟙 G.X := by
    apply Over.OverMorphism.ext
    apply AlgebraicGeometry.ext_of_isAffine
    apply (cancel_mono e.hom).mp
    change (q ≫ θ.hom.hom.left).appTop ≫ e.hom = (q ≫ 𝟙 G.X.left).appTop ≫ e.hom
    rw [Category.comp_id, Scheme.Hom.comp_appTop, Category.assoc, hq]
    ext x
    change Ideal.Quotient.mk J (σ x) = Ideal.Quotient.mk J x
    rw [← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self x))
  obtain ⟨z, hz⟩ := (mem_subgroupSchemePoints_iff G P Y y).mp
    ((mem_subgroupSchemePoints_equalizer_iff G θ (𝟙 G) Y y).mpr
      (by simpa only [Grp.id_hom_hom] using hy))
  have hzq : z.left ≫ i.left = q := congrArg Over.Hom.left hz
  have hr : RingHom.ker r.toRingHom = J := by
    apply le_antisymm
    · intro x hx
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      have h := congrArg (fun f : Γ(G.X.left, ⊤) ⟶ .of (A ⧸ J) ↦ f x) hq
      rw [← hzq, Scheme.Hom.comp_appTop, Category.assoc] at h
      change r x = 0 at hx
      change e.hom (z.left.appTop (r x)) = Ideal.Quotient.mk J x at h
      rw [hx, map_zero, map_zero] at h
      exact h.symm
    · refine Ideal.span_le.mpr ?_
      rintro _ ⟨x, rfl⟩
      have h := congrArg (fun f : K ⟶ G ↦ f.hom.hom.left.appTop.hom x)
        (equalizerSubobject_arrow_comp θ (𝟙 G))
      change r (σ x - x) = 0
      rw [map_sub]
      apply sub_eq_zero.mpr
      change i.left.appTop.hom (θ.hom.hom.left.appTop.hom x) = i.left.appTop.hom x
      simpa only [Grp.comp_hom_hom, Over.comp_left, Scheme.Hom.comp_appTop, Grp.id_hom_hom,
        Over.id_left, Category.comp_id, CommRingCat.comp_apply] using h
  let : Algebra.Smooth ℝ A := (smooth_over_affine_iff G.X).mp inferInstance
  have hJ : Algebra.Smooth ℝ (A ⧸ J) :=
    ⟨formallySmooth_involution_quotient σ hsigma,
      Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  have hQ : Algebra.Smooth ℝ (A ⧸ RingHom.ker r.toRingHom) := hr.symm ▸ hJ
  exact (smooth_over_affine_iff K.X).mpr
    (@Algebra.Smooth.of_equiv ℝ _ _ _ _ _ _ _ hQ
      (Ideal.quotientKerAlgEquivOfSurjective (f := r) hi))

end Langlands.AlgebraicGeometry
