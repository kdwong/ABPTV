import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Unramified.Field

/-! # Reducedness of smooth affine schemes over a field -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open scoped TensorProduct

namespace Langlands.AlgebraicGeometry

private theorem isReduced_etale_of_domain (R B : Type*) [CommRing R] [IsDomain R]
    [CommRing B] [Algebra R B] [Algebra.Etale R B] : _root_.IsReduced B := by
  let K := FractionRing R
  let : _root_.IsReduced (K ⊗[R] B) :=
    Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[R] B)
  exact isReduced_of_injective
    (Algebra.TensorProduct.includeRight : B →ₐ[R] K ⊗[R] B)
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R K))

private theorem isReduced_smooth_algebra (k B : Type*) [Field k] [CommRing B]
    [Algebra k B] [Algebra.Smooth k B] : _root_.IsReduced B := by
  obtain ⟨s, hs, hstd⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth k B
  have hred (x : B) (hx : x ∈ s) : _root_.IsReduced (Localization.Away x) := by
    have h := RingHom.isStandardSmooth_algebraMap.mpr (hstd x hx)
    obtain ⟨n, f, _, hf⟩ := h.exists_etale_mvPolynomial
    let : Algebra (MvPolynomial (Fin n) k) (Localization.Away x) := f.toAlgebra
    let : Algebra.Etale (MvPolynomial (Fin n) k) (Localization.Away x) :=
      RingHom.etale_algebraMap.mp hf
    exact isReduced_etale_of_domain (MvPolynomial (Fin n) k) (Localization.Away x)
  constructor
  intro z hz
  apply eq_zero_of_localization z
  intro m hm
  have h : ¬ s ⊆ m := by
    intro hsm
    exact hm.ne_top (top_unique (hs ▸ Ideal.span_le.mpr hsm))
  obtain ⟨x, hx, hxm⟩ := Set.not_subset.mp h
  let : _root_.IsReduced (Localization.Away x) := hred x hx
  have hzero : algebraMap B (Localization.Away x) z = 0 :=
    (hz.map (algebraMap B (Localization.Away x))).eq_zero
  have hu : IsUnit (algebraMap B (Localization.AtPrime m) x) :=
    IsLocalization.map_units (M := m.primeCompl) (Localization.AtPrime m) ⟨x, hxm⟩
  rw [← IsLocalization.Away.lift_eq (S := Localization.Away x) x hu z,
    hzero, map_zero]

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A smooth affine scheme over a field is reduced.

Blueprint: affine_group_schemes.smooth_reduced_over_field
-/
theorem isReduced_of_affine_smooth_over_field {k : Type u} [Field k]
    {X : Scheme.{u}} [IsAffine X] (f : X ⟶ Spec (CommRingCat.of k))
    [Smooth f] : IsReduced X := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (X.isoSpec.inv ≫ f)
  have h : Smooth (Spec.map φ) := by rw [hφ]; infer_instance
  let : Algebra k Γ(X, ⊤) := φ.hom.toAlgebra
  let : Algebra.Smooth k Γ(X, ⊤) := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp h)
  let : _root_.IsReduced Γ(X, ⊤) := isReduced_smooth_algebra k Γ(X, ⊤)
  exact isReduced_of_isAffine_isReduced X

end Langlands.AlgebraicGeometry
