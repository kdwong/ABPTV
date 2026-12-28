import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.ScalarDescent
import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.AffineFibres
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-! # Denominators on a general affine fibre -/

noncomputable section

open scoped TensorProduct

namespace Langlands.HarishChandra.Orbit

/-- The localization at a minimal prime of a reduced ring is a field.

Blueprint: harish_chandra.generic_fibre
-/
theorem field_at_minimal {A : Type*} [CommRing A] [IsReduced A] (p : Ideal A) [p.IsPrime]
    (hp : p ∈ minimalPrimes A) : IsField (Localization p.primeCompl) := by
  rw [IsLocalRing.isField_iff_maximalIdeal_eq,← Localization.AtPrime.map_eq_maximalIdeal,
    ← IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes _ _ ⊥ hp,Ideal.map_bot]
  exact nilradical_eq_zero _

set_option backward.isDefEq.respectTransparency false in
/-- A nilpotent difference yields a scalar in any reduced extension over a field.

Blueprint: harish_chandra.generic_fibre
-/
theorem localized_scalar {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (F E : Type*) [Field F] [CharZero F] [CommRing E] [IsReduced E] [Algebra A F]
    [Algebra A E] [Algebra F E] [IsScalarTower A F E] (f : B →ₐ[A] E) (x : B)
    (hx : IsNilpotent (x ⊗ₜ[A] 1 - 1 ⊗ₜ[A] x)) : ∃ c : F, f x = algebraMap F E c := by
  let i : E →ₐ[F] E ⊗[F] E := Algebra.TensorProduct.includeLeft
  let j : E →ₐ[F] E ⊗[F] E := Algebra.TensorProduct.includeRight
  let a := (i.restrictScalars A).comp f
  let b := (j.restrictScalars A).comp f
  have hn := hx.map (Algebra.TensorProduct.productMap a b)
  rw [map_sub] at hn
  change IsNilpotent (a x * b 1 - a 1 * b x) at hn
  rw [map_one,map_one,mul_one,one_mul] at hn
  exact scalar_of_nilpotent_difference (f x) hn

set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
/-- On each component there is a denominator nonzero at its generic point.

Blueprint: harish_chandra.generic_fibre
-/
theorem denominator {k B : Type*} [Field k] [IsAlgClosed k] [CharZero k] [CommRing B]
    [IsReduced B] [Algebra k B] [Algebra.FiniteType k B] (A : Subalgebra k B)
    (p : Ideal A) [p.IsPrime] (hp : p ∈ minimalPrimes A) (x : B)
    (h : ∀ u v : B →ₐ[k] k, (∀ a ∈ A, u a = v a) → u x = v x) :
    ∃ d : A, d ∉ p ∧ d.val * x ∈ A := by
  have : IsReduced A := ⟨fun _ h ↦ Subtype.ext (h.map A.val).eq_zero⟩
  let M := p.primeCompl
  let F := Localization M
  let E := Localization (Algebra.algebraMapSubmonoid B M)
  let : Algebra F E := localizationAlgebra M B
  have : IsScalarTower A F E := isScalarTower_localizationAlgebra (Rₘ := F) (Sₘ := E) M B
  let := (field_at_minimal p hp).toField
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let f := IsScalarTower.toAlgHom A B E
  obtain ⟨c,hc⟩ := localized_scalar F E f x (nilpotent_difference A x h)
  obtain ⟨⟨a,s⟩,ha⟩ := IsLocalization.surj M c
  change c * algebraMap A F s.val = algebraMap A F a at ha
  have hz : algebraMap B E (s.val.val * x - a.val) = 0 := by
    change algebraMap B E (algebraMap A B s.val * x - algebraMap A B a) = 0
    rw [map_sub,map_mul,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply A F E s.val,IsScalarTower.algebraMap_apply A F E a]
    change algebraMap F E (algebraMap A F s.val) * f x - algebraMap F E (algebraMap A F a) = 0
    rw [hc,mul_comm,← map_mul,ha,sub_self]
  obtain ⟨⟨_,⟨u,hu,rfl⟩⟩,he⟩ := (IsLocalization.map_eq_zero_iff
    (Algebra.algebraMapSubmonoid B M) E _).mp hz
  change u.val * (s.val.val * x - a.val) = 0 at he
  rw [mul_sub,sub_eq_zero,← mul_assoc] at he
  refine ⟨u * s.val,M.mul_mem hu s.property,?_⟩
  change u.val * s.val.val * x ∈ A
  rw [he]
  exact A.mul_mem u.property a.property

end Langlands.HarishChandra.Orbit
